-- Prove2me | Definitions.hex_2c.hex_91.Def_Polychromatic418967fa_Branch253_Segment001
-- name    : Polychromatic418967fa_Branch253_Segment001
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-21T18:44:15.775191+00:00
-- url     : https://prove2.me/theorems/2c914f03-acb5-4e0b-9ee2-a6568ed16391
-- title:
--   Polychromatic branch proof segment
-- statement:
--   Checked segment of the pinned Polychromatic branch proof. Kernel types, definition values and allowed axioms match the original proof.
-- source:
--   https://github.com/b-mehta/Polychromatic/blob/418967fa27405f92343e1e1c98c268793d90f914/Polychromatic/FourThree/Compute.lean

import Definitions.hex_c1.hex_a3.Def_Polychromatic418967fa_Helpers016
import Definitions.hex_20.hex_df.Def_Polychromatic418967fa_Branch253_Segment000
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.defProp false

def Polychromatic418967fa.branch_253_segment_001 : allB 204 253 :=
  allB_succ' 51 203 253 (Eq.refl Bool.true) (allA_of_3_1 51 203 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ'
  52 202 253 (Eq.refl Bool.true) (allA_succ_of_accept 51 202 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 202 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 202 253 (accept_3_3 50 202 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 202 253 (Polychromatic418967fa.accept_14_7_6_1_1_1656
  49 202 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 202 253
  (Polychromatic418967fa.accept_9_3_4_1_1_22 48 202 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 202 253 (accept_3_3 47 202 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 202 253 (Polychromatic418967fa.accept_16_14_10_13_1_2768 46 202 253 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 202 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 45 202 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 202 253 (accept_3_3 44 202 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 202 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 202 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 202 253
  (Polychromatic418967fa.accept_9_6_4_1_1_390 42 202 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 202 253 (accept_3_3 41 202 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 202 253 (Polychromatic418967fa.accept_7_5_6_1_1_407 40 202 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 202 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 202 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 202 253 (accept_3_3 38 202 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 202 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 37 202 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 202 253
  (Polychromatic418967fa.accept_15_6_7_13_1_1666 36 202 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 202 253 (accept_3_3 35 202 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 202 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 34 202 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 202 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 33 202 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 202 253 (accept_3_3 32 202 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 202 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 202 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 202 253
  (Polychromatic418967fa.accept_7_2_6_1_1_73 30 202 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 202 253 (accept_3_3 29 202 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 202 253 (Polychromatic418967fa.accept_12_4_10_1_1_706 28 202 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 202 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 202 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 202 253 (accept_3_3 26 202 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 202 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 25 202 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 202 253
  (Polychromatic418967fa.accept_9_6_4_1_1_390 24 202 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 202 253 (accept_3_3 23 202 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 202 253 (Polychromatic418967fa.accept_13_9_7_6_1_1673 22 202 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 202 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 21 202 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 202 253 (accept_3_3 20 202 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 202 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 202 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 202 253
  (Polychromatic418967fa.accept_19_18_12_6_1_7187 18 202 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 202 253 (accept_3_3 17 202 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 202 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 16 202 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 202 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 202 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 202 253 (accept_3_3 14 202 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 202 253
  (Polychromatic418967fa.accept_19_13_12_6_1_11362 13 202 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 202 253 (Polychromatic418967fa.accept_7_5_6_1_1_407 12 202 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 202 253 (accept_3_3 11 202 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 202 253 (Polychromatic418967fa.accept_19_10_12_6_1_7171 10 202 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 202 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 9 202 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 202 253 (accept_3_3 8 202 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  202 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 202 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 202 253 (Polychromatic418967fa.accept_9_6_4_1_1_390 6 202 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 202 253 (accept_3_3 5 202 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 202 253 (Polychromatic418967fa.accept_12_4_10_1_1_706 4 202 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 202 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 3 202 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 202 253 (accept_3_3 2 202 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  202 253 (Polychromatic418967fa.accept_10_1_2_3_1_1910 1 202 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 202 253)))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 53 201 253 (Eq.refl
  Bool.true) (allA_succ_of_accept 52 201 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 52 201 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 201 253 (Polychromatic418967fa.accept_9_6_3_1_1_155
  51 201 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 201 253 (accept_3_3 50
  201 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 201 253
  (Polychromatic418967fa.accept_9_4_3_1_1_154 49 201 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 48 201 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 48 201 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 201 253 (accept_3_3 47 201 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 46 201 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 46 201 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 201 253 (Polychromatic418967fa.accept_7_3_5_1_1_72 45
  201 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 201 253 (accept_3_3 44
  201 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 201 253
  (Polychromatic418967fa.accept_9_7_3_1_1_386 43 201 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 42 201 253 (Polychromatic418967fa.accept_9_6_3_1_1_155 42 201 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 201 253 (accept_3_3 41 201 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 40 201 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 201 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 201 253 (Polychromatic418967fa.accept_7_4_5_1_1_418
  39 201 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 201 253 (accept_3_3 38
  201 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 201 253
  (Polychromatic418967fa.accept_15_7_6_13_1_936 37 201 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 36 201 253 (Polychromatic418967fa.accept_8_4_1_5_1_186 36 201 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 201 253 (accept_3_3 35 201 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 34 201 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 34 201 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 201 253 (Polychromatic418967fa.accept_9_6_3_1_1_155
  33 201 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 201 253 (accept_3_3 32
  201 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 201 253
  (Polychromatic418967fa.accept_7_3_5_1_1_72 31 201 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 30 201 253 (Polychromatic418967fa.accept_18_12_3_1_1_3685 30 201 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 201 253 (accept_3_3 29 201 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 28 201 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 201 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 201 253 (Polychromatic418967fa.accept_7_6_5_1_1_416
  27 201 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 201 253 (accept_3_3 26
  201 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 201 253
  (Polychromatic418967fa.accept_7_4_5_1_1_418 25 201 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 24 201 253 (Polychromatic418967fa.accept_7_3_5_1_1_72 24 201 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 201 253 (accept_3_3 23 201 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 22 201 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 22 201 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 201 253
  (Polychromatic418967fa.accept_16_5_9_13_1_3845 21 201 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 201 253 (accept_3_3 20 201 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 201 253 (Polychromatic418967fa.accept_15_4_6_13_1_956 19 201 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 201 253 (Polychromatic418967fa.accept_7_4_5_1_1_418 18 201 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 201 253 (accept_3_3 17 201 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 201 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 201 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 201 253
  (Polychromatic418967fa.accept_9_6_3_1_1_155 15 201 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 201 253 (accept_3_3 14 201 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 201 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 13 201 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 201 253 (Polychromatic418967fa.accept_8_4_1_5_1_186 12 201 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 201 253 (accept_3_3 11 201 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 201 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 10 201 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 201 253
  (Polychromatic418967fa.accept_18_9_3_1_1_2559 9 201 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 201 253 (accept_3_3 8 201 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  201 253 (Polychromatic418967fa.accept_9_7_3_1_1_386 7 201 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 201 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 6 201 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 201 253 (accept_3_3 5 201 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 201 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 201 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 201 253
  (Polychromatic418967fa.accept_7_3_5_1_1_72 3 201 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 201 253 (accept_3_3 2 201 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  201 253 (Polychromatic418967fa.accept_16_1_9_13_1_1822 1 201 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 201 253))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 54 200 253 (Eq.refl
  Bool.true) (allA_of_3_1 54 200 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 55 199 253 (Eq.refl Bool.true)
  (allA_succ_of_accept 54 199 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 199 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 199 253 (accept_3_3 53 199 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 52 199 253 (Polychromatic418967fa.accept_16_4_7_13_1_2795 52 199 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 199 253
  (Polychromatic418967fa.accept_7_2_3_1_1_10 51 199 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 199 253 (accept_3_3 50 199 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 199 253 (Polychromatic418967fa.accept_13_10_4_6_1_3224 49 199 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 199 253 (Polychromatic418967fa.accept_13_9_4_6_1_1005 48 199 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 199 253 (accept_3_3 47 199 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 199 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 46 199 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 199 253
  (Polychromatic418967fa.accept_20_5_19_13_1_6717 45 199 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 199 253 (accept_3_3 44 199 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 199 253 (Polychromatic418967fa.accept_22_21_1_11_1_13840 43 199 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 199 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 42
  199 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 199 253 (accept_3_3 41
  199 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 199 253
  (Polychromatic418967fa.accept_7_5_3_1_1_424 40 199 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 39 199 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 39 199 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 199 253 (accept_3_3 38 199 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 37 199 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 37 199 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 199 253 (Polychromatic418967fa.accept_10_6_9_3_1_935
  36 199 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 199 253 (accept_3_3 35
  199 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 199 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 34 199 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 33 199 253 (Polychromatic418967fa.accept_7_5_3_1_1_424 33 199 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 199 253 (accept_3_3 32 199 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 31 199 253 (Polychromatic418967fa.accept_13_5_4_6_1_2371 31 199 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 199 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 30 199 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 199 253 (accept_3_3 29 199 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 199 253 (Polychromatic418967fa.accept_13_2_4_6_1_2356 28 199 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 199 253 (Polychromatic418967fa.accept_25_2_24_3_1_4507 27 199 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 199 253 (accept_3_3 26 199 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 199 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 25 199 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 199 253
  (Polychromatic418967fa.accept_10_4_9_3_1_1907 24 199 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 199 253 (accept_3_3 23 199 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 199 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 199 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 199 253 (Polychromatic418967fa.accept_15_6_4_13_1_403 21 199 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 199 253 (accept_3_3 20 199 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 199 253 (Polychromatic418967fa.accept_7_5_3_1_1_424 19 199 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 199 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 18 199 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 199 253 (accept_3_3 17 199 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 199 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 16 199 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 199 253 (Polychromatic418967fa.accept_13_2_4_6_1_2356 15 199 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 199 253 (accept_3_3 14 199 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 199 253 (Polychromatic418967fa.accept_19_13_9_6_1_4393 13 199
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 199 253
  (Polychromatic418967fa.accept_7_5_3_1_1_424 12 199 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 199 253 (accept_3_3 11 199 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 199 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 199 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 199 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 9 199 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 199 253 (accept_3_3 8 199 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 199 253 (Polychromatic418967fa.accept_13_7_4_6_1_3221 7 199 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 199 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 6 199 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 199 253 (accept_3_3 5 199 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  199 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 4 199 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 199 253 (Polychromatic418967fa.accept_17_3_12_15_1_1203 3 199 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 199 253 (accept_3_3 2 199 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 199 253 (Polychromatic418967fa.accept_17_1_12_15_1_1263 1 199
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 199
  253))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 56 198 253 (Eq.refl Bool.true)
  (allA_succ_of_gcd 55 198 253 11 5 18 23 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 54 198 253 (Polychromatic418967fa.accept_15_9_3_13_1_1686 54 198 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 198 253 (accept_3_3 53 198 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 198 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 52 198 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 198 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 51 198 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 198 253 (accept_3_3 50 198 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 198 253 (Polychromatic418967fa.accept_13_10_3_6_1_1003 49 198 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 198 253 (Polychromatic418967fa.accept_7_6_2_1_1_214 48 198 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 198 253 (accept_3_3 47 198 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 198 253 (Polychromatic418967fa.accept_10_6_8_3_1_930 46 198 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 198 253
  (Polychromatic418967fa.accept_7_3_2_1_1_225 45 198 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 44 198 253 11 4 18 23 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 43 198 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 198 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 198 253
  (Polychromatic418967fa.accept_15_12_3_13_1_4481 42 198 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 198 253 (accept_3_3 41 198 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 198 253 (Polychromatic418967fa.accept_13_1_3_6_1_158 40 198 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 198 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 198 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 198 253 (accept_3_3 38 198 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 198 253
  (Polychromatic418967fa.accept_25_12_23_3_1_15474 37 198 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 198 253 (Polychromatic418967fa.accept_10_6_8_3_1_930 36 198 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 198 253 (accept_3_3 35 198 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 198 253 (Polychromatic418967fa.accept_7_6_2_1_1_214 34 198 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 198 253 11 3 18 23 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 198 253 (accept_3_3 32
  198 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 198 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 31 198 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 30 198 253 (Polychromatic418967fa.accept_17_13_11_15_1_5556 30 198 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 198 253 (accept_3_3 29 198 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 198 253 (Polychromatic418967fa.accept_20_8_18_13_1_8326 28 198 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 198 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 27 198 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 198 253 (accept_3_3 26 198 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 198 253 (Polychromatic418967fa.accept_10_5_8_3_1_229 25 198 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 198 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 24 198 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 198 253 (accept_3_3 23 198 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 22 198 253 11 2 18 23 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 198 253 (Polychromatic418967fa.accept_10_1_8_3_1_947 21 198 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 198 253 (accept_3_3 20 198 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 198 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 19
  198 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 198 253
  (Polychromatic418967fa.accept_13_5_3_6_1_3278 18 198 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 198 253 (accept_3_3 17 198 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 198 253 (Polychromatic418967fa.accept_10_6_8_3_1_930 16 198 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 198 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 198 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 198 253 (accept_3_3 14 198 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 198 253 (Polychromatic418967fa.accept_7_6_2_1_1_214 13 198 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 198 253
  (Polychromatic418967fa.accept_15_12_3_13_1_4481 12 198 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 11 198 253 11 1 18 23 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 10 198 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 10 198 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 198 253
  (Polychromatic418967fa.accept_13_9_3_6_1_1661 9 198 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 198 253 (accept_3_3 8 198 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  198 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 198 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 198 253 (Polychromatic418967fa.accept_7_6_2_1_1_214 6 198 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 198 253 (accept_3_3 5 198 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 198 253 (Polychromatic418967fa.accept_16_4_6_13_1_1874 4 198 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 198 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 3 198 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 198 253 (accept_3_3 2 198 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  198 253 (Polychromatic418967fa.accept_10_1_8_3_1_947 1 198 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 198 253)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 57 197 253 (Eq.refl
  Bool.true) (allA_of_3_1 57 197 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 58 196 253 (Eq.refl Bool.true)
  (allA_succ_of_accept 57 196 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 57 196 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 196 253 (accept_3_3 56 196 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 55 196 253 (Polychromatic418967fa.accept_13_3_1_6_1_509 55 196 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 196 253
  (Polychromatic418967fa.accept_13_2_1_6_1_2365 54 196 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 196 253 (accept_3_3 53 196 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 196 253 (Polychromatic418967fa.accept_17_1_9_15_1_3186 52 196 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 196 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 51 196 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 196 253 (accept_3_3 50 196 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 196 253 (Polychromatic418967fa.accept_8_1_4_5_1_48 49 196 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 196 253
  (Polychromatic418967fa.accept_9_3_7_1_1_143 48 196 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 196 253 (accept_3_3 47 196 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 196 253 (Polychromatic418967fa.accept_12_10_4_1_1_1843 46 196 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 196 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 45 196 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 196 253 (accept_3_3 44 196 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 196 253 (Polychromatic418967fa.accept_18_7_16_1_1_4951 43 196 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 196 253
  (Polychromatic418967fa.accept_9_6_7_1_1_145 42 196 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 196 253 (accept_3_3 41 196 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 196 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 40 196 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 196 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 39 196 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 196 253 (accept_3_3 38 196 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 196 253 (Polychromatic418967fa.accept_10_7_6_3_1_927 37 196 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 196 253
  (Polychromatic418967fa.accept_21_15_7_1_1_6326 36 196 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 196 253 (accept_3_3 35 196 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 196 253 (Polychromatic418967fa.accept_12_10_4_1_1_1843 34 196 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 196 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 33 196 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 196 253 (accept_3_3 32 196 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 196 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 31 196 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 196 253
  (Polychromatic418967fa.accept_9_3_7_1_1_143 30 196 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 196 253 (accept_3_3 29 196 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 196 253 (Polychromatic418967fa.accept_10_8_6_3_1_1394 28 196 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 196 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 27 196 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 196 253 (accept_3_3 26 196 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 196 253 (Polychromatic418967fa.accept_8_1_4_5_1_48 25 196 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 196 253
  (Polychromatic418967fa.accept_9_6_7_1_1_145 24 196 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 196 253 (accept_3_3 23 196 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 196 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 22 196 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 196 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 21 196 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 196 253 (accept_3_3 20 196 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 196 253 (Polychromatic418967fa.accept_10_9_6_3_1_545 19 196 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 196 253
  (Polychromatic418967fa.accept_10_8_6_3_1_1394 18 196 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 196 253 (accept_3_3 17 196 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 196 253 (Polychromatic418967fa.accept_13_3_1_6_1_509 16 196 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 196 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 15 196 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 196 253 (accept_3_3 14 196 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 196 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 13 196 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 196 253
  (Polychromatic418967fa.accept_9_3_7_1_1_143 12 196 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 196 253 (accept_3_3 11 196 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 196 253 (Polychromatic418967fa.accept_12_10_4_1_1_1843 10 196 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 196 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 9 196 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 196 253 (accept_3_3 8 196 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 196 253 (Polychromatic418967fa.accept_10_7_6_3_1_927 7 196 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 196 253
  (Polychromatic418967fa.accept_9_6_7_1_1_145 6 196 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 196 253 (accept_3_3 5 196 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  196 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 4 196 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 196 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 3 196 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 196 253 (accept_3_3 2 196 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 196 253 (Polychromatic418967fa.accept_8_1_4_5_1_48 1 196 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 196
  253)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 59 195 253 (Eq.refl Bool.true)
  (allA_succ_of_accept 58 195 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 58 195 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 195 253 (Polychromatic418967fa.accept_9_3_6_1_1_24 57 195 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 195 253 (accept_3_3 56 195 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 195 253
  (Polychromatic418967fa.accept_25_5_20_3_1_15440 55 195 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 195 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 195 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 195 253 (accept_3_3 53 195 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 195 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 52 195 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 195 253
  (Polychromatic418967fa.accept_7_2_6_1_1_73 51 195 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 195 253 (accept_3_3 50 195 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 195 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 49 195 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 195 253 (Polychromatic418967fa.accept_9_3_6_1_1_24 48 195 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 195 253 (accept_3_3 47 195 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 195 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 46 195 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 195 253
  (Polychromatic418967fa.accept_12_9_3_1_1_303 45 195 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 195 253 (accept_3_3 44 195 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 195 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 43 195 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 195 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 195 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 195 253 (accept_3_3 41 195 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 195 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 195 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 195 253
  (Polychromatic418967fa.accept_9_3_6_1_1_24 39 195 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 195 253 (accept_3_3 38 195 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 195 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 37 195 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 195 253 (Polychromatic418967fa.accept_21_15_6_1_1_6306 36 195 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 195 253 (accept_3_3 35 195 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 195 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 195 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 195 253
  (Polychromatic418967fa.accept_7_5_6_1_1_407 33 195 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 195 253 (accept_3_3 32 195 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 195 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 31 195 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 195 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 195 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 195 253 (accept_3_3 29 195 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 195 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 195 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 195 253
  (Polychromatic418967fa.accept_10_7_5_3_1_542 27 195 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 195 253 (accept_3_3 26 195 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 195 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 25 195 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 195 253 (Polychromatic418967fa.accept_16_8_3_13_1_7295 24 195 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 195 253 (accept_3_3 23 195 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 195 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 195 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 195 253
  (Polychromatic418967fa.accept_9_3_6_1_1_24 21 195 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 195 253 (accept_3_3 20 195 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 195 253 (Polychromatic418967fa.accept_7_5_6_1_1_407 19 195 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 195 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 195 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 195 253 (accept_3_3 17 195 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 195 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 195 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 195 253
  (Polychromatic418967fa.accept_16_15_3_13_1_2818 15 195 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 195 253 (accept_3_3 14 195 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 195 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 13 195 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 195 253 (Polychromatic418967fa.accept_7_5_6_1_1_407 12 195 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 195 253 (accept_3_3 11 195 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 195 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 10
  195 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 195 253
  (Polychromatic418967fa.accept_7_2_6_1_1_73 9 195 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 195 253 (accept_3_3 8 195 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  195 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 7 195 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 195 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 195 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 195 253 (accept_3_3 5 195 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 195 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 195 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 195 253
  (Polychromatic418967fa.accept_9_3_6_1_1_24 3 195 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 195 253 (accept_3_3 2 195 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  195 253 (Polychromatic418967fa.accept_16_1_3_13_1_2785 1 195 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 195 253))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 60 194 253
  (Eq.refl Bool.true) (allA_of_3_1 60 194 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 61 193 253 (Eq.refl
  Bool.true) (allA_succ_of_accept 60 193 253 (Polychromatic418967fa.accept_8_4_1_5_1_186 60 193 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 193 253 (accept_3_3 59 193 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 193 253 (Polychromatic418967fa.accept_19_1_3_6_1_5827 58 193 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 193 253
  (Polychromatic418967fa.accept_9_3_4_1_1_22 57 193 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 193 253 (accept_3_3 56 193 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 193 253 (Polychromatic418967fa.accept_19_17_3_6_1_8662 55 193 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 193 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 54 193 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 193 253 (accept_3_3 53 193 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 193 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 52 193 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 193 253
  (Polychromatic418967fa.accept_9_6_4_1_1_390 51 193 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 193 253 (accept_3_3 50 193 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 193 253 (Polychromatic418967fa.accept_21_7_4_1_1_3300 49 193 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 193 253 (Polychromatic418967fa.accept_9_3_4_1_1_22 48 193 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 193 253 (accept_3_3 47 193 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 193 253 (Polychromatic418967fa.accept_14_4_11_1_1_940 46 193 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 193 253
  (Polychromatic418967fa.accept_7_3_4_1_1_71 45 193 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 193 253 (accept_3_3 44 193 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 193 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 43 193 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 193 253 (Polychromatic418967fa.accept_9_6_4_1_1_390 42 193 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 193 253 (accept_3_3 41 193 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 193 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 40 193 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 193 253
  (Polychromatic418967fa.accept_9_3_4_1_1_22 39 193 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 193 253 (accept_3_3 38 193 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 193 253 (Polychromatic418967fa.accept_16_5_1_13_1_1053 37 193 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 193 253 (Polychromatic418967fa.accept_8_4_1_5_1_186 36 193 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 193 253 (accept_3_3 35 193 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 193 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 34 193 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 193 253
  (Polychromatic418967fa.accept_7_5_4_1_1_412 33 193 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 193 253 (accept_3_3 32 193 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 193 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 31 193 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 193 253 (Polychromatic418967fa.accept_9_3_4_1_1_22 30 193 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 193 253 (accept_3_3 29 193 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 193 253 (Polychromatic418967fa.accept_8_4_1_5_1_186 28 193 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 193 253
  (Polychromatic418967fa.accept_19_8_3_6_1_9982 27 193 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 193 253 (accept_3_3 26 193 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 193 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 25 193 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 193 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 24 193 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 193 253 (accept_3_3 23 193 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 193 253 (Polychromatic418967fa.accept_24_22_1_13_1_15473 22 193 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 193 253
  (Polychromatic418967fa.accept_9_3_4_1_1_22 21 193 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 193 253 (accept_3_3 20 193 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 193 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 19 193 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 193 253 (Polychromatic418967fa.accept_13_5_11_6_1_505 18 193 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 193 253 (accept_3_3 17 193 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 193 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 16 193 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 193 253
  (Polychromatic418967fa.accept_9_6_4_1_1_390 15 193 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 193 253 (accept_3_3 14 193 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 193 253 (Polychromatic418967fa.accept_21_13_4_1_1_942 13 193 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 193 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 12 193 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 193 253 (accept_3_3 11 193 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 193 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 10 193 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 193 253
  (Polychromatic418967fa.accept_16_9_1_13_1_1850 9 193 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 193 253 (accept_3_3 8 193 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  193 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 7 193 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 193 253 (Polychromatic418967fa.accept_9_6_4_1_1_390 6 193 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 193 253 (accept_3_3 5 193 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 193 253 (Polychromatic418967fa.accept_8_4_1_5_1_186 4 193 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 193 253
  (Polychromatic418967fa.accept_7_3_4_1_1_71 3 193 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 193 253 (accept_3_3 2 193 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  193 253 (Polychromatic418967fa.accept_19_1_3_6_1_5827 1 193 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 193 253))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 62 192 253
  (Eq.refl Bool.true) (allA_succ_of_accept 61 192 253 (Polychromatic418967fa.accept_7_5_3_1_1_424 61 192 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 192 253
  (Polychromatic418967fa.accept_7_4_3_1_1_87 60 192 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 192 253 (accept_3_3 59 192 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 192 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 58 192 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 192 253 (Polychromatic418967fa.accept_13_5_10_6_1_2361 57 192 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 192 253 (accept_3_3 56 192 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 192 253 (Polychromatic418967fa.accept_10_5_2_3_1_239 55 192
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 192 253
  (Polychromatic418967fa.accept_7_5_3_1_1_424 54 192 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 192 253 (accept_3_3 53 192 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 192 253 (Polychromatic418967fa.accept_9_7_3_1_1_386 52 192 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 192 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 51 192 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 192 253 (accept_3_3 50 192 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 192 253 (Polychromatic418967fa.accept_9_4_3_1_1_154 49 192 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 192 253
  (Polychromatic418967fa.accept_13_9_10_6_1_1028 48 192 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 192 253 (accept_3_3 47 192 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 192 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 46 192 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 192 253 (Polychromatic418967fa.accept_10_5_2_3_1_239 45 192 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 192 253 (accept_3_3 44 192 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 192 253 (Polychromatic418967fa.accept_9_7_3_1_1_386 43 192 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 192 253
  (Polychromatic418967fa.accept_9_6_3_1_1_155 42 192 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 192 253 (accept_3_3 41 192 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 192 253 (Polychromatic418967fa.accept_7_5_3_1_1_424 40 192 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 192 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 39 192 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 192 253 (accept_3_3 38 192 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 192 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 37 192 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 192 253
  (Polychromatic418967fa.accept_21_15_3_1_1_6338 36 192 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 192 253 (accept_3_3 35 192 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 192 253 (Polychromatic418967fa.accept_9_7_3_1_1_386 34 192 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 192 253 (Polychromatic418967fa.accept_7_5_3_1_1_424 33 192 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 192 253 (accept_3_3 32 192 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 192 253 (Polychromatic418967fa.accept_9_4_3_1_1_154 31 192 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 192 253
  (Polychromatic418967fa.accept_7_2_3_1_1_10 30 192 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 192 253 (accept_3_3 29 192 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 192 253 (Polychromatic418967fa.accept_13_2_10_6_1_1676 28 192 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 192 253 (Polychromatic418967fa.accept_17_10_5_15_1_4332 27 192 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 192 253 (accept_3_3 26 192 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 192 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 25 192 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 192 253
  (Polychromatic418967fa.accept_9_6_3_1_1_155 24 192 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 192 253 (accept_3_3 23 192 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 192 253 (Polychromatic418967fa.accept_9_4_3_1_1_154 22 192 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 192 253 (Polychromatic418967fa.accept_10_1_2_3_1_1910 21 192 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 192 253 (accept_3_3 20 192 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 192 253 (Polychromatic418967fa.accept_7_5_3_1_1_424 19 192 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 192 253
  (Polychromatic418967fa.accept_7_4_3_1_1_87 18 192 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 192 253 (accept_3_3 17 192 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 192 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 16 192 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 192 253 (Polychromatic418967fa.accept_9_6_3_1_1_155 15 192 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 192 253 (accept_3_3 14 192 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 192 253 (Polychromatic418967fa.accept_9_4_3_1_1_154 13 192 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 192 253
  (Polychromatic418967fa.accept_7_5_3_1_1_424 12 192 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 192 253 (accept_3_3 11 192 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 192 253 (Polychromatic418967fa.accept_15_10_12_13_1_2585 10 192 253 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 9 192 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 9 192 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 192 253 (accept_3_3 8 192 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 192 253 (Polychromatic418967fa.accept_9_7_3_1_1_386 7 192 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 192 253
  (Polychromatic418967fa.accept_9_6_3_1_1_155 6 192 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 192 253 (accept_3_3 5 192 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  192 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 4 192 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 192 253 (Polychromatic418967fa.accept_13_3_10_6_1_2382 3 192 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 192 253 (accept_3_3 2 192 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 192 253 (Polychromatic418967fa.accept_10_1_2_3_1_1910 1 192 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 192
  253)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 63 191 253 (Eq.refl Bool.true)
  (allA_of_3_1 63 191 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 64 190 253 (Eq.refl Bool.true)
  (allA_succ_of_accept 63 190 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 190 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 190 253 (accept_3_3 62 190 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 61 190 253 (Polychromatic418967fa.accept_15_1_10_13_1_939 61 190 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 190 253
  (Polychromatic418967fa.accept_27_6_1_10_1_15472 60 190 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 190 253 (accept_3_3 59 190 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 190 253 (Polychromatic418967fa.accept_14_2_8_1_1_1647 58 190 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 190 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 57 190 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 190 253 (accept_3_3 56 190 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 190 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 55
  190 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 190 253
  (Polychromatic418967fa.accept_13_2_8_6_1_2390 54 190 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 190 253 (accept_3_3 53 190 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 190 253 (Polychromatic418967fa.accept_12_4_10_1_1_706 52 190 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 190 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 190 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 190 253 (accept_3_3 50 190 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 190 253 (Polychromatic418967fa.accept_14_7_8_1_1_1621 49 190 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 190 253
  (Polychromatic418967fa.accept_15_3_10_13_1_2605 48 190 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 47 190 253 (accept_3_3 47 190 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 46 190 253 (Polychromatic418967fa.accept_15_1_10_13_1_939 46 190 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 190 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 45 190 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 190 253 (accept_3_3 44 190 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 190 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 43
  190 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 190 253
  (Polychromatic418967fa.accept_15_12_10_13_1_4497 42 190 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 190 253 (accept_3_3 41 190 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 190 253 (Polychromatic418967fa.accept_12_4_10_1_1_706 40 190 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 190 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 190 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 190 253 (accept_3_3 38 190 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 190 253
  (Polychromatic418967fa.accept_13_11_8_6_1_1023 37 190 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 36 190 253 (Polychromatic418967fa.accept_25_11_15_3_1_15471 36 190 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 190 253 (accept_3_3 35 190 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 190 253 (Polychromatic418967fa.accept_15_4_10_13_1_2565 34 190 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 190 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 33 190 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 190 253 (accept_3_3 32 190 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 190 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 190 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 190 253 (Polychromatic418967fa.accept_14_2_8_1_1_1647 30 190 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 190 253 (accept_3_3 29 190 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 190 253 (Polychromatic418967fa.accept_12_4_10_1_1_706 28 190
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 190 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 27 190 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 190 253 (accept_3_3 26 190 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 190 253 (Polychromatic418967fa.accept_20_5_10_13_1_6754 25 190 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 190 253 (Polychromatic418967fa.accept_13_11_8_6_1_1023 24 190 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 190 253 (accept_3_3 23 190 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 190 253 (Polychromatic418967fa.accept_20_2_10_13_1_6766 22 190
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 190 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 21 190 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 190 253 (accept_3_3 20 190 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 190 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 190 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 190 253 (Polychromatic418967fa.accept_15_3_10_13_1_2605 18 190 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 190 253 (accept_3_3 17 190 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 190 253 (Polychromatic418967fa.accept_12_4_10_1_1_706 16 190
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 190 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 15 190 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 190 253 (accept_3_3 14 190 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 190 253 (Polychromatic418967fa.accept_18_13_10_1_1_9025 13 190 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 190 253 (Polychromatic418967fa.accept_15_12_10_13_1_4497 12 190 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 190 253 (accept_3_3 11 190 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 190 253 (Polychromatic418967fa.accept_16_10_14_13_1_1870 10
  190 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 190 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 9 190 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 190 253 (accept_3_3 8 190 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  190 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 190 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 190 253 (Polychromatic418967fa.accept_24_6_22_13_1_8579 6 190 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 190 253 (accept_3_3 5 190 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 190 253 (Polychromatic418967fa.accept_12_4_10_1_1_706 4 190 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 190 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 3 190 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 190 253 (accept_3_3 2 190 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  190 253 (Polychromatic418967fa.accept_13_1_8_6_1_1016 1 190 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 190 253)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 65 189 253
  (Eq.refl Bool.true) (allA_succ_of_accept 64 189 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 64 189 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 189 253
  (Polychromatic418967fa.accept_12_3_9_1_1_290 63 189 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 189 253 (accept_3_3 62 189 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 189 253 (Polychromatic418967fa.accept_13_9_7_6_1_1673 61 189 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 189 253 (Polychromatic418967fa.accept_18_6_9_1_1_3769 60 189 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 189 253 (accept_3_3 59 189 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 189 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 58 189 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 189 253
  (Polychromatic418967fa.accept_18_3_9_1_1_3690 57 189 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 189 253 (accept_3_3 56 189 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 189 253 (Polychromatic418967fa.accept_14_13_7_1_1_1618 55 189 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 189 253 (Polychromatic418967fa.accept_10_4_9_3_1_1907 54 189 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 189 253 (accept_3_3 53 189 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 189 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 52 189 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 189 253
  (Polychromatic418967fa.accept_12_3_9_1_1_290 51 189 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 189 253 (accept_3_3 50 189 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 189 253 (Polychromatic418967fa.accept_15_4_9_13_1_2582 49 189 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 189 253 (Polychromatic418967fa.accept_13_9_7_6_1_1673 48 189 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 189 253 (accept_3_3 47 189 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 189 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 46 189 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 189 253
  (Polychromatic418967fa.accept_19_7_18_6_1_3095 45 189 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 189 253 (accept_3_3 44 189 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 189 253 (Polychromatic418967fa.accept_13_4_7_6_1_2359 43 189 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 189 253 (Polychromatic418967fa.accept_18_6_9_1_1_3769 42 189 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 189 253 (accept_3_3 41 189 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 189 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 189 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 189 253
  (Polychromatic418967fa.accept_12_3_9_1_1_290 39 189 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 189 253 (accept_3_3 38 189 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 189 253 (Polychromatic418967fa.accept_15_7_9_13_1_3451 37 189 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 189 253 (Polychromatic418967fa.accept_10_6_9_3_1_935 36 189 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 189 253 (accept_3_3 35 189 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 189 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 34 189 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 189 253
  (Polychromatic418967fa.accept_15_3_9_13_1_1681 33 189 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 189 253 (accept_3_3 32 189 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 189 253 (Polychromatic418967fa.accept_19_12_18_6_1_14021 31 189 253 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 30 189 253 (Polychromatic418967fa.accept_13_4_7_6_1_2359 30 189 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 189 253 (accept_3_3 29 189 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 189 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 189 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 189 253
  (Polychromatic418967fa.accept_12_3_9_1_1_290 27 189 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 189 253 (accept_3_3 26 189 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 189 253 (Polychromatic418967fa.accept_13_12_7_6_1_1015 25 189 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 189 253 (Polychromatic418967fa.accept_10_4_9_3_1_1907 24 189 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 189 253 (accept_3_3 23 189 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 189 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 22 189 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 189 253
  (Polychromatic418967fa.accept_17_4_2_15_1_1254 21 189 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 189 253 (accept_3_3 20 189 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 189 253 (Polychromatic418967fa.accept_15_4_9_13_1_2582 19 189 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 189 253 (Polychromatic418967fa.accept_15_3_9_13_1_1681 18 189 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 189 253 (accept_3_3 17 189 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 189 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 189 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 189 253
  (Polychromatic418967fa.accept_12_3_9_1_1_290 15 189 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 189 253 (accept_3_3 14 189 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 189 253 (Polychromatic418967fa.accept_14_13_7_1_1_1618 13 189 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 189 253 (Polychromatic418967fa.accept_13_12_7_6_1_1015 12 189 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 189 253 (accept_3_3 11 189 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 189 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 10 189 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 189 253
  (Polychromatic418967fa.accept_13_9_7_6_1_1673 9 189 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 189 253 (accept_3_3 8 189 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  189 253 (Polychromatic418967fa.accept_15_7_9_13_1_3451 7 189 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 189 253 (Polychromatic418967fa.accept_10_6_9_3_1_935 6 189 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 189 253 (accept_3_3 5 189 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 189 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 189 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 189 253
  (Polychromatic418967fa.accept_12_3_9_1_1_290 3 189 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 189 253 (accept_3_3 2 189 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  189 253 (Polychromatic418967fa.accept_13_1_7_6_1_142 1 189 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 189 253))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 66 188 253
  (Eq.refl Bool.true) (allA_of_3_1 66 188 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 67 187 253 (Eq.refl
  Bool.true) (allA_succ_of_gcd 66 187 253 11 6 17 23 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 65 187 253 (accept_3_3 65 187 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 187 253 (Polychromatic418967fa.accept_10_4_7_3_1_54 64 187 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 187 253 (Polychromatic418967fa.accept_13_11_5_6_1_519 63 187
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 187 253 (accept_3_3 62 187
  253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 187 253
  (Polychromatic418967fa.accept_25_11_12_3_1_15470 61 187 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 187 253 (Polychromatic418967fa.accept_7_4_5_1_1_418 60 187 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 187 253 (accept_3_3 59 187 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 187 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 58 187 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 187 253
  (Polychromatic418967fa.accept_9_3_7_1_1_143 57 187 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 187 253 (accept_3_3 56 187 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 55
  187 253 11 5 17 23 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 54 187 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 187 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 187 253 (accept_3_3 53 187 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 52 187 253 (Polychromatic418967fa.accept_7_3_5_1_1_72 52 187 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 187 253 (Polychromatic418967fa.accept_9_6_7_1_1_145
  51 187 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 187 253 (accept_3_3 50
  187 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 187 253
  (Polychromatic418967fa.accept_9_4_7_1_1_379 49 187 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 48 187 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 48 187 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 187 253 (accept_3_3 47 187 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 46 187 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 46 187 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 187 253 (Polychromatic418967fa.accept_7_3_5_1_1_72 45
  187 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 187 253 11 4 17 23 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 187 253
  (Polychromatic418967fa.accept_13_4_5_6_1_3201 43 187 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 42 187 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 187 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 187 253 (accept_3_3 41 187 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 40 187 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 40 187 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 187 253 (Polychromatic418967fa.accept_7_4_5_1_1_418
  39 187 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 187 253 (accept_3_3 38
  187 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 187 253
  (Polychromatic418967fa.accept_13_11_5_6_1_519 37 187 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 36 187 253 (Polychromatic418967fa.accept_10_6_7_3_1_547 36 187 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 187 253 (accept_3_3 35 187 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 34 187 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 187 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 187 253 11 3 17 23 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 187 253 (accept_3_3 32 187 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 187 253 (Polychromatic418967fa.accept_7_3_5_1_1_72 31 187 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 187 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 30 187 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 187 253 (accept_3_3 29 187 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 187 253 (Polychromatic418967fa.accept_19_9_16_6_1_5774 28 187 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 187 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 27 187 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 187 253 (accept_3_3 26 187 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 187 253 (Polychromatic418967fa.accept_7_4_5_1_1_418 25 187 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 187 253
  (Polychromatic418967fa.accept_7_3_5_1_1_72 24 187 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 187 253 (accept_3_3 23 187 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22
  187 253 11 2 17 23 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 21 187 253 (Polychromatic418967fa.accept_9_3_7_1_1_143 21 187 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 187 253 (accept_3_3 20 187 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 19 187 253 (Polychromatic418967fa.accept_25_19_12_3_1_15469 19 187 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 187 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 18 187 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 187 253 (accept_3_3 17 187 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 187 253 (Polychromatic418967fa.accept_10_6_7_3_1_547 16 187 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 187 253 (Polychromatic418967fa.accept_9_6_7_1_1_145 15 187 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 187 253 (accept_3_3 14 187 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 187 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 13 187 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 187 253
  (Polychromatic418967fa.accept_9_3_7_1_1_143 12 187 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 11 187 253 11 1 17 23 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 10 187 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 187 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 187 253 (Polychromatic418967fa.accept_15_9_7_13_1_1664
  9 187 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 187 253 (accept_3_3 8
  187 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 187 253
  (Polychromatic418967fa.accept_19_7_16_6_1_4400 7 187 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 6 187 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 187 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 187 253 (accept_3_3 5 187 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 4 187 253 (Polychromatic418967fa.accept_7_4_5_1_1_418 4 187 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 187 253 (Polychromatic418967fa.accept_7_3_5_1_1_72 3
  187 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 187 253 (accept_3_3 2 187
  253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 187 253
  (Polychromatic418967fa.accept_13_1_5_6_1_1048 1 187 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 187 253))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 68 186 253 (Eq.refl
  Bool.true) (allA_succ_of_accept 67 186 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 67 186 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 186 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 66
  186 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 186 253 (accept_3_3 65
  186 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 186 253
  (Polychromatic418967fa.accept_15_4_6_13_1_956 64 186 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 63 186 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 186 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 186 253 (accept_3_3 62 186 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 61 186 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 61 186 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 186 253
  (Polychromatic418967fa.accept_16_12_10_13_1_1042 60 186 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 186 253 (accept_3_3 59 186 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 186 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 58 186 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 186 253 (Polychromatic418967fa.accept_9_3_6_1_1_24 57 186 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 186 253 (accept_3_3 56 186 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 186 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 55
  186 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 186 253
  (Polychromatic418967fa.accept_7_5_4_1_1_412 54 186 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 186 253 (accept_3_3 53 186 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 186 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 52 186 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 186 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 186 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 186 253 (accept_3_3 50 186 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 186 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 49 186 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 186 253
  (Polychromatic418967fa.accept_9_3_6_1_1_24 48 186 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 186 253 (accept_3_3 47 186 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 186 253 (Polychromatic418967fa.accept_13_7_4_6_1_3221 46 186 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 186 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 45 186 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 186 253 (accept_3_3 44 186 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 186 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 186 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 186 253
  (Polychromatic418967fa.accept_19_4_15_6_1_9954 42 186 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 186 253 (accept_3_3 41 186 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 186 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 40 186 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 186 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 186 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 186 253 (accept_3_3 38 186 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 186 253 (Polychromatic418967fa.accept_10_7_6_3_1_927 37 186 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 186 253
  (Polychromatic418967fa.accept_13_10_4_6_1_3224 36 186 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 186 253 (accept_3_3 35 186 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 186 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 34 186 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 186 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 33 186 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 186 253 (accept_3_3 32 186 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 186 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 186 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 186 253
  (Polychromatic418967fa.accept_9_3_6_1_1_24 30 186 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 186 253 (accept_3_3 29 186 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 186 253 (Polychromatic418967fa.accept_10_8_6_3_1_1394 28 186 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 186 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 186 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 186 253 (accept_3_3 26 186 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 186 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 25 186 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 186 253
  (Polychromatic418967fa.accept_7_3_4_1_1_71 24 186 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 186 253 (accept_3_3 23 186 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 186 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 22 186 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 186 253 (Polychromatic418967fa.accept_9_3_6_1_1_24 21 186 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 186 253 (accept_3_3 20 186 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 186 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 186 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 186 253
  (Polychromatic418967fa.accept_10_8_6_3_1_1394 18 186 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 186 253 (accept_3_3 17 186 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 186 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 16 186 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 186 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 186 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 186 253 (accept_3_3 14 186 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 186 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 13 186 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 186 253
  (Polychromatic418967fa.accept_7_5_4_1_1_412 12 186 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 186 253 (accept_3_3 11 186 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 186 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 10 186 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 186 253 (Polychromatic418967fa.accept_10_9_6_3_1_545 9 186 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 186 253 (accept_3_3 8 186 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 186 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 186 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 186 253
  (Polychromatic418967fa.accept_24_6_18_13_1_15468 6 186 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 186 253 (accept_3_3 5 186 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 186 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 4 186 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 186 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 186 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 186 253 (accept_3_3 2 186 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 186 253
  (Polychromatic418967fa.accept_17_1_16_15_1_4315 1 186 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_one 186 253)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 69 185 253 (Eq.refl
  Bool.true) (allA_of_3_1 69 185 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 70 184 253 (Eq.refl Bool.true)
  (allA_succ_of_gcd 69 184 253 23 3 8 11 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 68 184 253 (accept_3_3 68 184 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 184 253 (Polychromatic418967fa.accept_10_7_4_3_1_560 67 184 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 184 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 66 184 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 184 253 (accept_3_3 65 184 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 184 253 (Polychromatic418967fa.accept_13_12_2_6_1_2396 64 184 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 184 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 63 184 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 184 253 (accept_3_3 62 184 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 184 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 61 184 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 184 253 (Polychromatic418967fa.accept_9_6_4_1_1_390 60 184 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 184 253 (accept_3_3 59 184 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 184 253 (Polychromatic418967fa.accept_12_10_4_1_1_1843 58 184 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 184 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 57 184 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 184 253 (accept_3_3 56 184 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 184 253 (Polychromatic418967fa.accept_7_6_2_1_1_214 55 184 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 184 253 (Polychromatic418967fa.accept_15_9_4_13_1_4482 54 184 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 184 253 (accept_3_3 53 184 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 184 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 52 184 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 184 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 51 184 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 184 253 (accept_3_3 50 184 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 184 253 (Polychromatic418967fa.accept_10_9_4_3_1_539 49 184 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 184 253 (Polychromatic418967fa.accept_7_6_2_1_1_214 48 184 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 184 253 (accept_3_3 47 184 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 46 184 253 23 2 8 11 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 184 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 45 184 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 184 253 (accept_3_3 44 184 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 184 253 (Polychromatic418967fa.accept_9_7_4_1_1_391
  43 184 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 184 253
  (Polychromatic418967fa.accept_9_6_4_1_1_390 42 184 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 184 253 (accept_3_3 41 184 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 184 253 (Polychromatic418967fa.accept_13_1_2_6_1_515 40 184 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 184 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 39 184 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 184 253 (accept_3_3 38 184 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 184 253 (Polychromatic418967fa.accept_10_7_4_3_1_560 37 184 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 184 253
  (Polychromatic418967fa.accept_13_10_2_6_1_1044 36 184 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 184 253 (accept_3_3 35 184 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 184 253 (Polychromatic418967fa.accept_7_6_2_1_1_214 34 184 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 184 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 33 184 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 184 253 (accept_3_3 32 184 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 184 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 31 184 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 184 253
  (Polychromatic418967fa.accept_9_3_4_1_1_22 30 184 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 184 253 (accept_3_3 29 184 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 184 253 (Polychromatic418967fa.accept_16_12_8_13_1_6073 28 184 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 184 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 27 184 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 184 253 (accept_3_3 26 184 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 184 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 25 184 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 184 253
  (Polychromatic418967fa.accept_7_3_2_1_1_225 24 184 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 23 184 253 23 1 8 11 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 22 184 253 (Polychromatic418967fa.accept_12_10_4_1_1_1843 22 184 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 184 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 21 184 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 184 253 (accept_3_3 20 184 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 184 253 (Polychromatic418967fa.accept_10_9_4_3_1_539
  19 184 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 184 253
  (Polychromatic418967fa.accept_25_18_9_3_1_15437 18 184 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 184 253 (accept_3_3 17 184 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 184 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 16 184 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 184 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 15 184 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 184 253 (accept_3_3 14 184 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 184 253 (Polychromatic418967fa.accept_7_6_2_1_1_214
  13 184 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 184 253
  (Polychromatic418967fa.accept_9_3_4_1_1_22 12 184 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 184 253 (accept_3_3 11 184 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 184 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 10 184 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 184 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 9 184 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 184 253 (accept_3_3 8 184 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 184 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 7 184 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 184 253
  (Polychromatic418967fa.accept_7_6_2_1_1_214 6 184 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 184 253 (accept_3_3 5 184 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  184 253 (Polychromatic418967fa.accept_13_4_2_6_1_1043 4 184 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 184 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 3 184 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 184 253 (accept_3_3 2 184 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 184 253 (Polychromatic418967fa.accept_13_1_2_6_1_515 1 184 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 184
  253)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 71 183 253 (Eq.refl Bool.true)
  (allA_succ_of_accept 70 183 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 70 183 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 183 253 (Polychromatic418967fa.accept_9_6_3_1_1_155 69 183 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 183 253 (accept_3_3 68 183 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 183 253 (Polychromatic418967fa.accept_9_4_3_1_1_154
  67 183 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 183 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 66 183 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 183 253 (accept_3_3 65 183 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 183 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 64 183 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 183 253 (Polychromatic418967fa.accept_18_9_3_1_1_2559 63 183 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 183 253 (accept_3_3 62 183 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 183 253 (Polychromatic418967fa.accept_9_7_3_1_1_386 61 183 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 183 253
  (Polychromatic418967fa.accept_9_6_3_1_1_155 60 183 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 183 253 (accept_3_3 59 183 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 183 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 58 183 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 183 253 (Polychromatic418967fa.accept_12_9_3_1_1_303 57 183 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 183 253 (accept_3_3 56 183 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 183 253 (Polychromatic418967fa.accept_13_3_1_6_1_509 55 183
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 183 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 54 183 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 183 253 (accept_3_3 53 183 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 183 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 52 183 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 183 253 (Polychromatic418967fa.accept_9_6_3_1_1_155 51 183 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 183 253 (accept_3_3 50 183 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 183 253 (Polychromatic418967fa.accept_9_4_3_1_1_154 49 183 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 183 253
  (Polychromatic418967fa.accept_13_9_1_6_1_510 48 183 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 183 253 (accept_3_3 47 183 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 183 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 46 183 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 183 253 (Polychromatic418967fa.accept_12_9_3_1_1_303 45 183 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 183 253 (accept_3_3 44 183 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 183 253 (Polychromatic418967fa.accept_9_7_3_1_1_386 43 183 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 183 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 42 183 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 183 253 (accept_3_3 41 183 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 183 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 183 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 183 253 (Polychromatic418967fa.accept_15_9_3_13_1_1686 39 183 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 183 253 (accept_3_3 38 183 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 183 253 (Polychromatic418967fa.accept_19_18_12_6_1_7187 37 183
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 183 253
  (Polychromatic418967fa.accept_16_4_7_13_1_2795 36 183 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 183 253 (accept_3_3 35 183 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 183 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 183 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 183 253 (Polychromatic418967fa.accept_9_6_3_1_1_155 33 183 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 183 253 (accept_3_3 32 183 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 183 253 (Polychromatic418967fa.accept_9_4_3_1_1_154 31 183 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 183 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 30 183 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 183 253 (accept_3_3 29 183 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 183 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 183 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 183 253 (Polychromatic418967fa.accept_15_12_3_13_1_4481 27 183 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 183 253 (accept_3_3 26 183 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 183 253 (Polychromatic418967fa.accept_9_7_3_1_1_386 25 183 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 183 253
  (Polychromatic418967fa.accept_9_6_3_1_1_155 24 183 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 183 253 (accept_3_3 23 183 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 183 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 183 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 183 253 (Polychromatic418967fa.accept_12_9_3_1_1_303 21 183 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 183 253 (accept_3_3 20 183 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 183 253 (Polychromatic418967fa.accept_17_2_13_15_1_4349 19 183
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 183 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 18 183 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 183 253 (accept_3_3 17 183 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 183 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 183 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 183 253 (Polychromatic418967fa.accept_9_6_3_1_1_155 15 183 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 183 253 (accept_3_3 14 183 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 183 253 (Polychromatic418967fa.accept_9_4_3_1_1_154 13 183 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 183 253
  (Polychromatic418967fa.accept_15_12_3_13_1_4481 12 183 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 183 253 (accept_3_3 11 183 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 183 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 183 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 183 253 (Polychromatic418967fa.accept_12_9_3_1_1_303 9 183 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 183 253 (accept_3_3 8 183 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 183 253 (Polychromatic418967fa.accept_9_7_3_1_1_386 7
  183 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 183 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 6 183 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 183 253 (accept_3_3 5 183 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  183 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 183 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 183 253 (Polychromatic418967fa.accept_13_3_1_6_1_509 3 183 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 183 253 (accept_3_3 2 183 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 183 253 (Polychromatic418967fa.accept_15_1_3_13_1_2548 1 183 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 183
  253))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 72 182 253 (Eq.refl Bool.true)
  (allA_of_3_1 72 182 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 73 181 253 (Eq.refl Bool.true)
  (allA_succ_of_accept 72 181 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 72 181 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 181 253 (accept_3_3 71 181 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 70 181 253 (Polychromatic418967fa.accept_13_5_12_6_1_508 70 181 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 181 253
  (Polychromatic418967fa.accept_19_12_10_6_1_8668 69 181 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 68 181 253 (accept_3_3 68 181 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 67 181 253 (Polychromatic418967fa.accept_13_2_12_6_1_2394 67 181 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 181 253 (Polychromatic418967fa.accept_16_2_5_13_1_3842 66 181
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 181 253 (accept_3_3 65 181
  253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 181 253
  (Polychromatic418967fa.accept_17_13_11_15_1_5556 64 181 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 181 253 (Polychromatic418967fa.accept_14_7_13_1_1_922 63 181 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 181 253 (accept_3_3 62 181 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 181 253 (Polychromatic418967fa.accept_7_5_6_1_1_407 61 181 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 181 253
  (Polychromatic418967fa.accept_22_16_5_11_1_15467 60 181 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 181 253 (accept_3_3 59 181 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 181 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 58 181 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 181 253 (Polychromatic418967fa.accept_13_5_12_6_1_508 57 181
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 181 253 (accept_3_3 56 181
  253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 181 253
  (Polychromatic418967fa.accept_15_10_1_13_1_2609 55 181 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 181 253 (Polychromatic418967fa.accept_7_5_6_1_1_407 54 181 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 181 253 (accept_3_3 53 181 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 181 253 (Polychromatic418967fa.accept_10_2_1_3_1_233 52 181 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 181 253
  (Polychromatic418967fa.accept_7_2_6_1_1_73 51 181 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 181 253 (accept_3_3 50 181 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 181 253 (Polychromatic418967fa.accept_13_10_12_6_1_991 49 181 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 181 253 (Polychromatic418967fa.accept_10_8_1_3_1_1374 48 181 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 181 253 (accept_3_3 47 181 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 181 253 (Polychromatic418967fa.accept_13_7_12_6_1_1039 46 181
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 181 253
  (Polychromatic418967fa.accept_25_20_6_3_1_15466 45 181 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 181 253 (accept_3_3 44 181 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 181 253 (Polychromatic418967fa.accept_20_3_1_13_1_6742 43 181 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 181 253 (Polychromatic418967fa.accept_10_2_1_3_1_233 42 181
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 181 253 (accept_3_3 41 181
  253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 181 253
  (Polychromatic418967fa.accept_7_5_6_1_1_407 40 181 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 39 181 253 (Polychromatic418967fa.accept_17_5_11_15_1_5445 39 181 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 181 253 (accept_3_3 38 181 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 181 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 37 181 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 181 253
  (Polychromatic418967fa.accept_13_10_12_6_1_991 36 181 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 181 253 (accept_3_3 35 181 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 181 253 (Polychromatic418967fa.accept_16_2_5_13_1_3842 34 181 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 181 253 (Polychromatic418967fa.accept_7_5_6_1_1_407 33 181 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 181 253 (accept_3_3 32 181 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 181 253 (Polychromatic418967fa.accept_13_5_12_6_1_508 31 181 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 181 253
  (Polychromatic418967fa.accept_7_2_6_1_1_73 30 181 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 181 253 (accept_3_3 29 181 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 181 253 (Polychromatic418967fa.accept_10_8_1_3_1_1374 28 181 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 181 253 (Polychromatic418967fa.accept_15_12_1_13_1_3444 27 181 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 181 253 (accept_3_3 26 181 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 181 253 (Polychromatic418967fa.accept_15_10_1_13_1_2609 25 181
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 181 253
  (Polychromatic418967fa.accept_16_8_5_13_1_1021 24 181 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 181 253 (accept_3_3 23 181 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 181 253 (Polychromatic418967fa.accept_10_2_1_3_1_233 22 181 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 181 253 (Polychromatic418967fa.accept_14_7_13_1_1_922 21 181 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 181 253 (accept_3_3 20 181 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 181 253 (Polychromatic418967fa.accept_7_5_6_1_1_407 19 181 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 181 253
  (Polychromatic418967fa.accept_10_8_1_3_1_1374 18 181 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 181 253 (accept_3_3 17 181 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 181 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 16 181 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 181 253 (Polychromatic418967fa.accept_13_2_12_6_1_2394 15 181 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 181 253 (accept_3_3 14 181 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 181 253 (Polychromatic418967fa.accept_17_13_11_15_1_5556 13
  181 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 181 253
  (Polychromatic418967fa.accept_7_5_6_1_1_407 12 181 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 181 253 (accept_3_3 11 181 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 181 253 (Polychromatic418967fa.accept_13_10_12_6_1_991 10 181 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 181 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 9 181 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 181 253 (accept_3_3 8 181 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 181 253 (Polychromatic418967fa.accept_13_7_12_6_1_1039 7 181 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 181 253
  (Polychromatic418967fa.accept_22_6_5_11_1_12274 6 181 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 181 253 (accept_3_3 5 181 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  181 253 (Polychromatic418967fa.accept_17_4_11_15_1_3170 4 181 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 181 253 (Polychromatic418967fa.accept_15_3_1_13_1_1672 3 181 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 181 253 (accept_3_3 2 181 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 181 253 (Polychromatic418967fa.accept_16_1_5_13_1_1025 1 181
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 181
  253))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 74 180 253 (Eq.refl
  Bool.true) (allA_succ_of_accept 73 180 253 (Polychromatic418967fa.accept_7_3_5_1_1_72 73 180 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 180 253
  (Polychromatic418967fa.accept_16_8_4_13_1_1014 72 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 180 253 (accept_3_3 71 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 180 253 (Polychromatic418967fa.accept_13_5_11_6_1_505 70 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 180 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 69 180 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 180 253 (accept_3_3 68 180 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 180 253 (Polychromatic418967fa.accept_7_4_5_1_1_418 67 180 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 180 253
  (Polychromatic418967fa.accept_7_3_5_1_1_72 66 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 180 253 (accept_3_3 65 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 180 253 (Polychromatic418967fa.accept_24_16_12_13_1_1854 64 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 63 180 253 (Polychromatic418967fa.accept_24_15_12_13_1_15465 63 180 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 180 253 (accept_3_3 62 180 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 180 253
  (Polychromatic418967fa.accept_21_19_12_1_1_11027 61 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 180 253 (Polychromatic418967fa.accept_7_4_5_1_1_418 60 180 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 180 253 (accept_3_3 59 180 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 180 253 (Polychromatic418967fa.accept_25_8_5_3_1_15464 58 180 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 180 253
  (Polychromatic418967fa.accept_8_1_4_5_1_48 57 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 180 253 (accept_3_3 56 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 180 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 55 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 180 253 (Polychromatic418967fa.accept_16_6_4_13_1_3841 54 180 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 180 253 (accept_3_3 53 180 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 180 253 (Polychromatic418967fa.accept_7_3_5_1_1_72 52 180 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 180 253
  (Polychromatic418967fa.accept_19_13_9_6_1_4393 51 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 180 253 (accept_3_3 50 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 180 253 (Polychromatic418967fa.accept_8_1_4_5_1_48 49 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 180 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 48 180 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 180 253 (accept_3_3 47 180 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 180 253 (Polychromatic418967fa.accept_7_4_5_1_1_418 46 180 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 180 253
  (Polychromatic418967fa.accept_7_3_5_1_1_72 45 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 180 253 (accept_3_3 44 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 180 253 (Polychromatic418967fa.accept_13_4_11_6_1_1033 43 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 180 253 (Polychromatic418967fa.accept_17_8_10_15_1_9328 42 180 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 180 253 (accept_3_3 41 180 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 180 253 (Polychromatic418967fa.accept_16_8_4_13_1_1014 40 180
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 180 253
  (Polychromatic418967fa.accept_7_4_5_1_1_418 39 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 180 253 (accept_3_3 38 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 180 253 (Polychromatic418967fa.accept_19_18_9_6_1_5815 37 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 180 253 (Polychromatic418967fa.accept_17_2_10_15_1_1238 36 180 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 180 253 (accept_3_3 35 180 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 180 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 34 180 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 180 253
  (Polychromatic418967fa.accept_8_1_4_5_1_48 33 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 180 253 (accept_3_3 32 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 180 253 (Polychromatic418967fa.accept_7_3_5_1_1_72 31 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 180 253 (Polychromatic418967fa.accept_13_4_11_6_1_1033 30 180 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 180 253 (accept_3_3 29 180 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 180 253 (Polychromatic418967fa.accept_16_12_4_13_1_3827 28 180
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 180 253
  (Polychromatic418967fa.accept_7_6_5_1_1_416 27 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 180 253 (accept_3_3 26 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 180 253 (Polychromatic418967fa.accept_7_4_5_1_1_418 25 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 180 253 (Polychromatic418967fa.accept_7_3_5_1_1_72 24 180 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 180 253 (accept_3_3 23 180 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 180 253 (Polychromatic418967fa.accept_16_6_4_13_1_3841 22 180 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 180 253
  (Polychromatic418967fa.accept_13_8_11_6_1_1035 21 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 180 253 (accept_3_3 20 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 180 253 (Polychromatic418967fa.accept_17_2_10_15_1_1238 19 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 180 253 (Polychromatic418967fa.accept_7_4_5_1_1_418 18 180 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 180 253 (accept_3_3 17 180 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 180 253 (Polychromatic418967fa.accept_19_16_9_6_1_5799 16 180 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 180 253
  (Polychromatic418967fa.accept_19_15_9_6_1_8667 15 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 180 253 (accept_3_3 14 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 180 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 13 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 180 253 (Polychromatic418967fa.accept_16_12_4_13_1_3827 12 180 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 180 253 (accept_3_3 11 180 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 180 253 (Polychromatic418967fa.accept_7_3_5_1_1_72 10 180 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 180 253
  (Polychromatic418967fa.accept_8_1_4_5_1_48 9 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 180 253 (accept_3_3 8 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  180 253 (Polychromatic418967fa.accept_16_7_4_13_1_1057 7 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 180 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 6 180 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 180 253 (accept_3_3 5 180 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 180 253 (Polychromatic418967fa.accept_7_4_5_1_1_418 4 180 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 180 253
  (Polychromatic418967fa.accept_7_3_5_1_1_72 3 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 180 253 (accept_3_3 2 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  180 253 (Polychromatic418967fa.accept_8_1_4_5_1_48 1 180 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 180 253)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 75
  179 253 (Eq.refl Bool.true) (allA_of_3_1 75 179 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 76 178 253
  (Eq.refl Bool.true) (allA_succ_of_accept 75 178 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 75 178 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 178 253 (accept_3_3 74 178 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 178 253 (Polychromatic418967fa.accept_19_16_7_6_1_7201 73 178
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 178 253
  (Polychromatic418967fa.accept_7_2_3_1_1_10 72 178 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 178 253 (accept_3_3 71 178 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 178 253 (Polychromatic418967fa.accept_19_13_7_6_1_5826 70 178 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 178 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 69 178 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 178 253 (accept_3_3 68 178 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 178 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 67 178 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 178 253
  (Polychromatic418967fa.accept_9_3_7_1_1_143 66 178 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 178 253 (accept_3_3 65 178 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 178 253 (Polychromatic418967fa.accept_12_4_10_1_1_706 64 178 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 178 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 178 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 178 253 (accept_3_3 62 178 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 61 178 253 (Polychromatic418967fa.accept_7_5_3_1_1_424 61 178 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 178 253
  (Polychromatic418967fa.accept_7_4_3_1_1_87 60 178 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 178 253 (accept_3_3 59 178 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 178 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 58 178 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 178 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 57 178 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 178 253 (accept_3_3 56 178 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 178 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 55 178 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 178 253
  (Polychromatic418967fa.accept_7_5_3_1_1_424 54 178 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 178 253 (accept_3_3 53 178 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 178 253 (Polychromatic418967fa.accept_12_4_10_1_1_706 52 178 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 178 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 178 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 178 253 (accept_3_3 50 178 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 178 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 49 178 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 178 253
  (Polychromatic418967fa.accept_9_3_7_1_1_143 48 178 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 178 253 (accept_3_3 47 178 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 178 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 46 178 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 178 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 45 178 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 178 253 (accept_3_3 44 178 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 178 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 178 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 178 253
  (Polychromatic418967fa.accept_9_6_7_1_1_145 42 178 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 178 253 (accept_3_3 41 178 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 178 253 (Polychromatic418967fa.accept_7_5_3_1_1_424 40 178 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 178 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 178 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 178 253 (accept_3_3 38 178 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 178 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 37 178 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 178 253
  (Polychromatic418967fa.accept_10_6_8_3_1_930 36 178 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 178 253 (accept_3_3 35 178 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 178 253 (Polychromatic418967fa.accept_21_13_10_1_1_6292 34 178 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 178 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 33 178 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 178 253 (accept_3_3 32 178 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 178 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 178 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 178 253
  (Polychromatic418967fa.accept_7_2_3_1_1_10 30 178 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 178 253 (accept_3_3 29 178 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 178 253 (Polychromatic418967fa.accept_12_4_10_1_1_706 28 178 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 178 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 178 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 178 253 (accept_3_3 26 178 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 178 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 25 178 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 178 253
  (Polychromatic418967fa.accept_9_6_7_1_1_145 24 178 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 178 253 (accept_3_3 23 178 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 178 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 22 178 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 178 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 21 178 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 178 253 (accept_3_3 20 178 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 178 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 178 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 178 253
  (Polychromatic418967fa.accept_7_4_3_1_1_87 18 178 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 178 253 (accept_3_3 17 178 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 178 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 16 178 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 178 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 178 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 178 253 (accept_3_3 14 178 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 178 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 13 178 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 178 253
  (Polychromatic418967fa.accept_7_5_3_1_1_424 12 178 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 178 253 (accept_3_3 11 178 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 178 253 (Polychromatic418967fa.accept_13_10_9_6_1_1026 10 178 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 178 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 9 178 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 178 253 (accept_3_3 8 178 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 178 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 178 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 178 253
  (Polychromatic418967fa.accept_9_6_7_1_1_145 6 178 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 178 253 (accept_3_3 5 178 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  178 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 4 178 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 178 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 178 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 178 253 (accept_3_3 2 178 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 178 253 (Polychromatic418967fa.accept_10_1_8_3_1_947 1 178 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 178
  253)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 77 177 253 (Eq.refl
  Bool.true) (allA_succ_of_accept 76 177 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 76 177 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 177 253 (Polychromatic418967fa.accept_9_3_6_1_1_24 75
  177 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 177 253 (accept_3_3 74
  177 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 177 253
  (Polychromatic418967fa.accept_7_3_2_1_1_225 73 177 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 72 177 253 (Polychromatic418967fa.accept_25_22_2_3_1_8243 72 177 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 177 253 (accept_3_3 71 177 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 70 177 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 70 177 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 177 253 (Polychromatic418967fa.accept_7_6_2_1_1_214
  69 177 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 177 253 (accept_3_3 68
  177 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 177 253
  (Polychromatic418967fa.accept_9_4_6_1_1_393 67 177 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 66 177 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 66 177 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 177 253 (accept_3_3 65 177 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 64 177 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 64 177 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 177 253 (Polychromatic418967fa.accept_12_3_9_1_1_290
  63 177 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 177 253 (accept_3_3 62
  177 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 177 253
  (Polychromatic418967fa.accept_9_7_6_1_1_709 61 177 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 60 177 253 (Polychromatic418967fa.accept_8_4_1_5_1_186 60 177 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 177 253 (accept_3_3 59 177 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 58 177 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 58 177 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 177 253 (Polychromatic418967fa.accept_9_3_6_1_1_24 57
  177 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 177 253 (accept_3_3 56
  177 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 177 253
  (Polychromatic418967fa.accept_7_6_2_1_1_214 55 177 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 54 177 253 (Polychromatic418967fa.accept_10_4_7_3_1_54 54 177 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 177 253 (accept_3_3 53 177 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 52 177 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 52 177 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 177 253 (Polychromatic418967fa.accept_12_3_9_1_1_290
  51 177 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 177 253 (accept_3_3 50
  177 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 177 253
  (Polychromatic418967fa.accept_9_4_6_1_1_393 49 177 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 48 177 253 (Polychromatic418967fa.accept_7_6_2_1_1_214 48 177 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 177 253 (accept_3_3 47 177 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 46 177 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 46 177 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 177 253 (Polychromatic418967fa.accept_7_3_2_1_1_225
  45 177 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 177 253 (accept_3_3 44
  177 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 177 253
  (Polychromatic418967fa.accept_9_7_6_1_1_709 43 177 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 42 177 253 (Polychromatic418967fa.accept_25_17_2_3_1_15463 42 177 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 177 253 (accept_3_3 41 177 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 177 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 177 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 177 253
  (Polychromatic418967fa.accept_9_3_6_1_1_24 39 177 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 177 253 (accept_3_3 38 177 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 177 253 (Polychromatic418967fa.accept_13_11_8_6_1_1023 37 177 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 177 253 (Polychromatic418967fa.accept_8_4_1_5_1_186 36 177 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 177 253 (accept_3_3 35 177 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 177 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 34 177 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 177 253
  (Polychromatic418967fa.accept_15_3_12_13_1_2549 33 177 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 177 253 (accept_3_3 32 177 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 177 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 31 177 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 177 253 (Polychromatic418967fa.accept_9_3_6_1_1_24 30 177 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 177 253 (accept_3_3 29 177 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 177 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 28
  177 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 177 253
  (Polychromatic418967fa.accept_7_6_2_1_1_214 27 177 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 177 253 (accept_3_3 26 177 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 177 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 25 177 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 177 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 24 177 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 177 253 (accept_3_3 23 177 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 177 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 22 177 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 177 253
  (Polychromatic418967fa.accept_9_3_6_1_1_24 21 177 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 177 253 (accept_3_3 20 177 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 177 253 (Polychromatic418967fa.accept_16_3_1_13_1_4968 19 177 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 177 253 (Polychromatic418967fa.accept_15_3_12_13_1_2549 18 177 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 177 253 (accept_3_3 17 177 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 177 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 177 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 177 253
  (Polychromatic418967fa.accept_10_5_7_3_1_561 15 177 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 177 253 (accept_3_3 14 177 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 177 253 (Polychromatic418967fa.accept_7_6_2_1_1_214 13 177 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 177 253 (Polychromatic418967fa.accept_8_4_1_5_1_186 12 177 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 177 253 (accept_3_3 11 177 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 177 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 10 177 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 177 253
  (Polychromatic418967fa.accept_16_9_1_13_1_1850 9 177 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 177 253 (accept_3_3 8 177 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  177 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 7 177 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 177 253 (Polychromatic418967fa.accept_7_6_2_1_1_214 6 177 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 177 253 (accept_3_3 5 177 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 177 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 177 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 177 253
  (Polychromatic418967fa.accept_7_3_2_1_1_225 3 177 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 177 253 (accept_3_3 2 177 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  177 253 (Polychromatic418967fa.accept_13_1_8_6_1_1016 1 177 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 177 253))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  78 176 253 (Eq.refl Bool.true) (allA_of_3_1 78 176 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 79 175 253
  (Eq.refl Bool.true) (allA_succ_of_accept 78 175 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 175 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 175 253 (accept_3_3 77 175 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 175 253 (Polychromatic418967fa.accept_14_6_7_1_1_78 76 175 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 175 253
  (Polychromatic418967fa.accept_9_3_4_1_1_22 75 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 175 253 (accept_3_3 74 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 175 253 (Polychromatic418967fa.accept_21_10_7_1_1_9464 73 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 175 253 (Polychromatic418967fa.accept_10_2_5_3_1_1408 72 175 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 175 253 (accept_3_3 71 175 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 175 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 70 175 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 175 253
  (Polychromatic418967fa.accept_9_6_4_1_1_390 69 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 175 253 (accept_3_3 68 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 175 253 (Polychromatic418967fa.accept_10_7_5_3_1_542 67 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 175 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 175 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 175 253 (accept_3_3 65 175 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 175 253 (Polychromatic418967fa.accept_14_8_7_1_1_1615 64 175 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 175 253
  (Polychromatic418967fa.accept_15_3_10_13_1_2605 63 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 175 253 (accept_3_3 62 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 175 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 61 175 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 175 253 (Polychromatic418967fa.accept_9_6_4_1_1_390 60 175 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 175 253 (accept_3_3 59 175 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 175 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 58
  175 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 175 253
  (Polychromatic418967fa.accept_9_3_4_1_1_22 57 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 175 253 (accept_3_3 56 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 175 253 (Polychromatic418967fa.accept_14_13_7_1_1_1618 55 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 175 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 175 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 175 253 (accept_3_3 53 175 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 175 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 52 175 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 175 253
  (Polychromatic418967fa.accept_9_6_4_1_1_390 51 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 175 253 (accept_3_3 50 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 175 253 (Polychromatic418967fa.accept_15_4_10_13_1_2565 49 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 175 253 (Polychromatic418967fa.accept_9_3_4_1_1_22 48 175 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 175 253 (accept_3_3 47 175 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 175 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 46 175 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 175 253
  (Polychromatic418967fa.accept_17_11_5_15_1_8144 45 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 175 253 (accept_3_3 44 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 175 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 43 175 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 175 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 175 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 175 253 (accept_3_3 41 175 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 175 253 (Polychromatic418967fa.accept_19_2_4_6_1_5738
  40 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 175 253
  (Polychromatic418967fa.accept_9_3_4_1_1_22 39 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 175 253 (accept_3_3 38 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 175 253 (Polychromatic418967fa.accept_10_7_5_3_1_542 37 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 175 253 (Polychromatic418967fa.accept_14_8_7_1_1_1615 36 175 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 175 253 (accept_3_3 35 175 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 175 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 175 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 175 253
  (Polychromatic418967fa.accept_9_6_4_1_1_390 33 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 175 253 (accept_3_3 32 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 175 253 (Polychromatic418967fa.accept_15_1_10_13_1_939 31 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 175 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 175 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 175 253 (accept_3_3 29 175 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 175 253 (Polychromatic418967fa.accept_10_8_5_3_1_543 28 175 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 175 253
  (Polychromatic418967fa.accept_10_7_5_3_1_542 27 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 175 253 (accept_3_3 26 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 175 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 25 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 175 253 (Polychromatic418967fa.accept_9_6_4_1_1_390 24 175 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 175 253 (accept_3_3 23 175 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 175 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 175 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 175 253
  (Polychromatic418967fa.accept_9_3_4_1_1_22 21 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 175 253 (accept_3_3 20 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 175 253 (Polychromatic418967fa.accept_15_4_10_13_1_2565 19 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 175 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 175 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 175 253 (accept_3_3 17 175 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 175 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 16 175 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 175 253
  (Polychromatic418967fa.accept_9_6_4_1_1_390 15 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 175 253 (accept_3_3 14 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 175 253 (Polychromatic418967fa.accept_14_13_7_1_1_1618 13 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 175 253 (Polychromatic418967fa.accept_9_3_4_1_1_22 12 175 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 175 253 (accept_3_3 11 175 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 175 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 175 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 175 253
  (Polychromatic418967fa.accept_29_9_1_21_1_15462 9 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 175 253 (accept_3_3 8 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  175 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 7 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 175 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 175 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 175 253 (accept_3_3 5 175 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 175 253 (Polychromatic418967fa.accept_15_4_10_13_1_2565 4 175 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 175 253
  (Polychromatic418967fa.accept_9_3_4_1_1_22 3 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 175 253 (accept_3_3 2 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  175 253 (Polychromatic418967fa.accept_15_1_10_13_1_939 1 175 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 175 253)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 80 174 253 (Eq.refl Bool.true) (allA_succ_of_accept 79 174 253 (Polychromatic418967fa.accept_4_3_2_1_1_50
  79 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 174 253
  (Polychromatic418967fa.accept_9_6_3_1_1_155 78 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 174 253 (accept_3_3 77 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 174 253 (Polychromatic418967fa.accept_9_4_3_1_1_154 76 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 174 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 75 174 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 174 253 (accept_3_3 74 174 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 174 253 (Polychromatic418967fa.accept_19_16_3_6_1_1941 73 174 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 174 253
  (Polychromatic418967fa.accept_7_2_6_1_1_73 72 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 174 253 (accept_3_3 71 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 174 253 (Polychromatic418967fa.accept_9_7_3_1_1_386 70 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 174 253 (Polychromatic418967fa.accept_9_6_3_1_1_155 69 174 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 174 253 (accept_3_3 68 174 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 174 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 67 174 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 174 253
  (Polychromatic418967fa.accept_13_1_5_6_1_1048 66 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 174 253 (accept_3_3 65 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 174 253 (Polychromatic418967fa.accept_13_12_5_6_1_1050 64 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 174 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 174 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 174 253 (accept_3_3 62 174 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 61 174 253 (Polychromatic418967fa.accept_7_5_6_1_1_407 61 174 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 174 253
  (Polychromatic418967fa.accept_9_6_3_1_1_155 60 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 174 253 (accept_3_3 59 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 174 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 58 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 174 253 (Polychromatic418967fa.accept_10_7_4_3_1_560 57 174 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 174 253 (accept_3_3 56 174 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 174 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 55 174 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 174 253
  (Polychromatic418967fa.accept_7_5_6_1_1_407 54 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 174 253 (accept_3_3 53 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 174 253 (Polychromatic418967fa.accept_9_7_3_1_1_386 52 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 174 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 174 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 174 253 (accept_3_3 50 174 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 174 253 (Polychromatic418967fa.accept_9_4_3_1_1_154 49 174 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 174 253
  (Polychromatic418967fa.accept_15_3_9_13_1_1681 48 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 174 253 (accept_3_3 47 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 174 253 (Polychromatic418967fa.accept_19_8_3_6_1_9982 46 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 174 253 (Polychromatic418967fa.accept_17_11_4_15_1_3150 45 174 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 174 253 (accept_3_3 44 174 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 174 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 174 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 174 253
  (Polychromatic418967fa.accept_9_6_3_1_1_155 42 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 174 253 (accept_3_3 41 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 174 253 (Polychromatic418967fa.accept_7_5_6_1_1_407 40 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 174 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 174 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 174 253 (accept_3_3 38 174 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 174 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 37 174 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 174 253
  (Polychromatic418967fa.accept_13_10_5_6_1_1671 36 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 174 253 (accept_3_3 35 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 174 253 (Polychromatic418967fa.accept_9_7_3_1_1_386 34 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 174 253 (Polychromatic418967fa.accept_7_5_6_1_1_407 33 174 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 174 253 (accept_3_3 32 174 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 174 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 174 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 174 253
  (Polychromatic418967fa.accept_7_2_6_1_1_73 30 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 174 253 (accept_3_3 29 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 174 253 (Polychromatic418967fa.accept_17_11_4_15_1_3150 28 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 174 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 174 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 174 253 (accept_3_3 26 174 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 174 253 (Polychromatic418967fa.accept_9_7_3_1_1_386 25 174 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 174 253
  (Polychromatic418967fa.accept_9_6_3_1_1_155 24 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 174 253 (accept_3_3 23 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 174 253 (Polychromatic418967fa.accept_9_4_3_1_1_154 22 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 174 253 (Polychromatic418967fa.accept_14_7_6_1_1_1656 21 174 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 174 253 (accept_3_3 20 174 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 174 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 174 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 174 253
  (Polychromatic418967fa.accept_15_3_9_13_1_1681 18 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 174 253 (accept_3_3 17 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 174 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 16 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 174 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 174 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 174 253 (accept_3_3 14 174 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 174 253 (Polychromatic418967fa.accept_9_4_3_1_1_154 13 174 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 174 253
  (Polychromatic418967fa.accept_7_5_6_1_1_407 12 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 174 253 (accept_3_3 11 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 174 253 (Polychromatic418967fa.accept_13_10_5_6_1_1671 10 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 174 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 9 174 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 174 253 (accept_3_3 8 174 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 174 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 174 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 174 253
  (Polychromatic418967fa.accept_9_6_3_1_1_155 6 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 174 253 (accept_3_3 5 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  174 253 (Polychromatic418967fa.accept_9_4_3_1_1_154 4 174 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 174 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 174 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 174 253 (accept_3_3 2 174 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 174 253 (Polychromatic418967fa.accept_13_1_5_6_1_1048 1 174 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 174
  253)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 81 173 253 (Eq.refl
  Bool.true) (allA_of_3_1 81 173 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 82 172 253 (Eq.refl Bool.true)
  (allA_succ_of_accept 81 172 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 81 172 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 172 253 (accept_3_3 80 172 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 79 172 253 (Polychromatic418967fa.accept_13_1_3_6_1_158 79 172 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 172 253
  (Polychromatic418967fa.accept_17_10_2_15_1_3179 78 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 172 253 (accept_3_3 77 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 172 253 (Polychromatic418967fa.accept_21_13_4_1_1_942 76 172 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 172 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 75 172 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 172 253 (accept_3_3 74 172 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 172 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 73
  172 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 172 253
  (Polychromatic418967fa.accept_16_8_12_13_1_3851 72 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 172 253 (accept_3_3 71 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 172 253 (Polychromatic418967fa.accept_12_10_4_1_1_1843 70 172 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 172 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 69 172 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 172 253 (accept_3_3 68 172 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 172 253
  (Polychromatic418967fa.accept_14_11_4_1_1_4255 67 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 66 172 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 66 172 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 172 253 (accept_3_3 65 172 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 64 172 253 (Polychromatic418967fa.accept_17_13_2_15_1_2151 64 172 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 172 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 63 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 172 253 (accept_3_3 62 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 172 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 61 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 172 253 (Polychromatic418967fa.accept_19_3_1_6_1_3114 60 172 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 172 253 (accept_3_3 59 172 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 172 253 (Polychromatic418967fa.accept_12_10_4_1_1_1843 58 172
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 172 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 57 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 172 253 (accept_3_3 56 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 172 253 (Polychromatic418967fa.accept_10_5_2_3_1_239 55 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 172 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 54 172 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 172 253 (accept_3_3 53 172 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 172 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 52 172 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 172 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 51 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 172 253 (accept_3_3 50 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 172 253 (Polychromatic418967fa.accept_8_1_4_5_1_48 49 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 172 253 (Polychromatic418967fa.accept_13_9_3_6_1_1661 48 172 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 172 253 (accept_3_3 47 172 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 172 253 (Polychromatic418967fa.accept_12_10_4_1_1_1843 46 172
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 172 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 45 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 172 253 (accept_3_3 44 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 172 253 (Polychromatic418967fa.accept_19_5_1_6_1_4361 43 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 172 253 (Polychromatic418967fa.accept_16_10_12_13_1_4950 42 172 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 172 253 (accept_3_3 41 172 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 172 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 40 172 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 172 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 39 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 172 253 (accept_3_3 38 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 172 253 (Polychromatic418967fa.accept_19_18_1_6_1_5807 37 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 172 253 (Polychromatic418967fa.accept_13_10_3_6_1_1003 36 172 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 172 253 (accept_3_3 35 172 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 172 253 (Polychromatic418967fa.accept_12_10_4_1_1_1843 34 172
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 172 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 33 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 172 253 (accept_3_3 32 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 172 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 31 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 172 253 (Polychromatic418967fa.accept_17_13_2_15_1_2151 30 172 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 172 253 (accept_3_3 29 172 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 172 253 (Polychromatic418967fa.accept_21_7_4_1_1_3300 28 172
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 172 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 27 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 172 253 (accept_3_3 26 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 172 253 (Polychromatic418967fa.accept_8_1_4_5_1_48 25 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 172 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 24 172 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 172 253 (accept_3_3 23 172 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 172 253 (Polychromatic418967fa.accept_12_10_4_1_1_1843 22 172 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 172 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 21 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 172 253 (accept_3_3 20 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 172 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 19 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 172 253 (Polychromatic418967fa.accept_13_5_3_6_1_3278 18 172 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 172 253 (accept_3_3 17 172 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 172 253 (Polychromatic418967fa.accept_18_16_10_1_1_3696 16 172
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 172 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 15 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 172 253 (accept_3_3 14 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 172 253 (Polychromatic418967fa.accept_17_13_2_15_1_2151 13 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 172 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 12 172 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 172 253 (accept_3_3 11 172 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 172 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 10 172 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 172 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 9 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 172 253 (accept_3_3 8 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  172 253 (Polychromatic418967fa.accept_17_7_2_15_1_1255 7 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 172 253 (Polychromatic418967fa.accept_15_6_7_13_1_1666 6 172 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 172 253 (accept_3_3 5 172 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 172 253 (Polychromatic418967fa.accept_16_4_12_13_1_990 4 172
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 172 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 3 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 172 253 (accept_3_3 2 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  172 253 (Polychromatic418967fa.accept_8_1_4_5_1_48 1 172 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 172 253))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 83 171 253 (Eq.refl Bool.true) (allA_succ_of_accept 82 171 253 (Polychromatic418967fa.accept_4_2_3_1_1_2
  82 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 171 253
  (Polychromatic418967fa.accept_7_4_3_1_1_87 81 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 171 253 (accept_3_3 80 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 171 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 79 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 171 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 171 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 171 253 (accept_3_3 77 171 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 171 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 76 171 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 171 253
  (Polychromatic418967fa.accept_7_5_3_1_1_424 75 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 171 253 (accept_3_3 74 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 171 253 (Polychromatic418967fa.accept_13_8_2_6_1_2385 73 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 171 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 72 171 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 171 253 (accept_3_3 71 171 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 70 171 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 70 171 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 171 253
  (Polychromatic418967fa.accept_12_9_3_1_1_303 69 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 171 253 (accept_3_3 68 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 171 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 67 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 171 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 171 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 171 253 (accept_3_3 65 171 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 171 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 64 171 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 171 253
  (Polychromatic418967fa.accept_17_12_1_15_1_5472 63 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 171 253 (accept_3_3 62 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 171 253 (Polychromatic418967fa.accept_7_5_3_1_1_424 61 171 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 171 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 60 171 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 171 253 (accept_3_3 59 171 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 171 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 58
  171 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 171 253
  (Polychromatic418967fa.accept_12_9_3_1_1_303 57 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 171 253 (accept_3_3 56 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 171 253 (Polychromatic418967fa.accept_20_15_11_13_1_11192 55 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 54 171 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 171 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 171 253 (accept_3_3 53 171 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 171 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 52 171 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 171 253
  (Polychromatic418967fa.accept_7_2_3_1_1_10 51 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 171 253 (accept_3_3 50 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 171 253 (Polychromatic418967fa.accept_13_10_2_6_1_1044 49 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 171 253 (Polychromatic418967fa.accept_10_8_1_3_1_1374 48 171 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 171 253 (accept_3_3 47 171 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 171 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 46 171 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 171 253
  (Polychromatic418967fa.accept_12_9_3_1_1_303 45 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 171 253 (accept_3_3 44 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 171 253 (Polychromatic418967fa.accept_13_4_2_6_1_1043 43 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 171 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 171 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 171 253 (accept_3_3 41 171 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 171 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 171 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 171 253
  (Polychromatic418967fa.accept_7_4_3_1_1_87 39 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 171 253 (accept_3_3 38 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 171 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 37 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 171 253 (Polychromatic418967fa.accept_13_10_2_6_1_1044 36 171 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 171 253 (accept_3_3 35 171 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 171 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 171 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 171 253
  (Polychromatic418967fa.accept_7_5_3_1_1_424 33 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 171 253 (accept_3_3 32 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 171 253 (Polychromatic418967fa.accept_21_10_3_1_1_3323 31 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 171 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 171 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 171 253 (accept_3_3 29 171 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 171 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 171 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 171 253
  (Polychromatic418967fa.accept_13_1_2_6_1_515 27 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 171 253 (accept_3_3 26 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 171 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 25 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 171 253 (Polychromatic418967fa.accept_16_8_11_13_1_7265 24 171 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 171 253 (accept_3_3 23 171 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 171 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 171 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 171 253
  (Polychromatic418967fa.accept_12_9_3_1_1_303 21 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 171 253 (accept_3_3 20 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 171 253 (Polychromatic418967fa.accept_7_5_3_1_1_424 19 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 171 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 171 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 171 253 (accept_3_3 17 171 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 171 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 171 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 171 253
  (Polychromatic418967fa.accept_20_15_11_13_1_11192 15 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 171 253 (accept_3_3 14 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 171 253 (Polychromatic418967fa.accept_22_13_17_11_1_5908 13 171 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 171 253 (Polychromatic418967fa.accept_7_5_3_1_1_424
  12 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 171 253 (accept_3_3 11
  171 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 171 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 10 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 9 171 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 9 171 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 171 253 (accept_3_3 8 171 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 7 171 253 (Polychromatic418967fa.accept_15_7_6_13_1_936 7 171 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 171 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 6
  171 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 171 253 (accept_3_3 5 171
  253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 171 253 (Polychromatic418967fa.accept_6_4_3_1_1_57
  4 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 171 253
  (Polychromatic418967fa.accept_17_3_1_15_1_6835 3 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 171 253 (accept_3_3 2 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  171 253 (Polychromatic418967fa.accept_13_1_2_6_1_515 1 171 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 171 253)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 84 170 253 (Eq.refl Bool.true) (allA_of_3_1 84 170 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 85 169 253 (Eq.refl Bool.true) (allA_succ_of_accept 84 169 253 (Polychromatic418967fa.accept_8_4_1_5_1_186
  84 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 169 253 (accept_3_3 83
  169 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 169 253
  (Polychromatic418967fa.accept_17_14_16_15_1_5509 82 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 169 253 (Polychromatic418967fa.accept_15_6_4_13_1_403 81 169 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 169 253 (accept_3_3 80 169 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 169 253 (Polychromatic418967fa.accept_17_11_16_15_1_5467 79
  169 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 169 253
  (Polychromatic418967fa.accept_9_6_7_1_1_145 78 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 169 253 (accept_3_3 77 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 169 253 (Polychromatic418967fa.accept_8_4_1_5_1_186 76 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 169 253 (Polychromatic418967fa.accept_9_3_7_1_1_143 75 169 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 169 253 (accept_3_3 74 169 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 169 253 (Polychromatic418967fa.accept_22_7_15_11_1_12261 73 169 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 169 253
  (Polychromatic418967fa.accept_17_4_16_15_1_1212 72 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 169 253 (accept_3_3 71 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 169 253 (Polychromatic418967fa.accept_15_10_4_13_1_4506 70 169 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 169 253 (Polychromatic418967fa.accept_9_6_7_1_1_145
  69 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 169 253 (accept_3_3 68
  169 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 169 253
  (Polychromatic418967fa.accept_9_4_7_1_1_379 67 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 66 169 253 (Polychromatic418967fa.accept_9_3_7_1_1_143 66 169 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 169 253 (accept_3_3 65 169 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 64 169 253 (Polychromatic418967fa.accept_10_4_9_3_1_1907 64 169 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 169 253
  (Polychromatic418967fa.accept_25_13_19_3_1_10031 63 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 169 253 (accept_3_3 62 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 169 253 (Polychromatic418967fa.accept_19_4_17_6_1_12656 61 169 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 169 253 (Polychromatic418967fa.accept_8_4_1_5_1_186
  60 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 169 253 (accept_3_3 59
  169 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 169 253
  (Polychromatic418967fa.accept_9_4_7_1_1_379 58 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 57 169 253 (Polychromatic418967fa.accept_9_3_7_1_1_143 57 169 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 169 253 (accept_3_3 56 169 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 55 169 253 (Polychromatic418967fa.accept_15_10_4_13_1_4506 55 169 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 169 253
  (Polychromatic418967fa.accept_10_4_9_3_1_1907 54 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 169 253 (accept_3_3 53 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 169 253 (Polychromatic418967fa.accept_8_4_1_5_1_186 52 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 169 253 (Polychromatic418967fa.accept_9_6_7_1_1_145 51 169 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 169 253 (accept_3_3 50 169 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 169 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 49 169 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 169 253
  (Polychromatic418967fa.accept_9_3_7_1_1_143 48 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 169 253 (accept_3_3 47 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 169 253 (Polychromatic418967fa.accept_10_6_9_3_1_935 46 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 169 253 (Polychromatic418967fa.accept_17_11_16_15_1_5467 45 169 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 169 253 (accept_3_3 44 169 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 169 253 (Polychromatic418967fa.accept_22_21_15_11_1_12260 43
  169 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 169 253
  (Polychromatic418967fa.accept_9_6_7_1_1_145 42 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 169 253 (accept_3_3 41 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 169 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 40 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 169 253 (Polychromatic418967fa.accept_9_3_7_1_1_143 39 169 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 169 253 (accept_3_3 38 169 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 169 253 (Polychromatic418967fa.accept_16_5_9_13_1_3845 37 169 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 169 253
  (Polychromatic418967fa.accept_8_4_1_5_1_186 36 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 169 253 (accept_3_3 35 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 169 253 (Polychromatic418967fa.accept_10_4_9_3_1_1907 34 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 169 253 (Polychromatic418967fa.accept_9_6_7_1_1_145 33 169 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 169 253 (accept_3_3 32 169 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 169 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 31 169 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 169 253
  (Polychromatic418967fa.accept_9_3_7_1_1_143 30 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 169 253 (accept_3_3 29 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 169 253 (Polychromatic418967fa.accept_8_4_1_5_1_186 28 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 169 253 (Polychromatic418967fa.accept_19_8_17_6_1_5728 27 169 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 169 253 (accept_3_3 26 169 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 169 253 (Polychromatic418967fa.accept_15_10_4_13_1_4506 25 169
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 169 253
  (Polychromatic418967fa.accept_9_6_7_1_1_145 24 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 169 253 (accept_3_3 23 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 169 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 22 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 169 253 (Polychromatic418967fa.accept_9_3_7_1_1_143 21 169 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 169 253 (accept_3_3 20 169 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 169 253 (Polychromatic418967fa.accept_20_19_9_13_1_2598 19 169 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 169 253
  (Polychromatic418967fa.accept_17_1_16_15_1_4315 18 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 169 253 (accept_3_3 17 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 169 253 (Polychromatic418967fa.accept_10_6_9_3_1_935 16 169 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 169 253 (Polychromatic418967fa.accept_9_6_7_1_1_145 15 169 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 169 253 (accept_3_3 14 169 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 169 253 (Polychromatic418967fa.accept_9_4_7_1_1_379
  13 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 169 253
  (Polychromatic418967fa.accept_8_4_1_5_1_186 12 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 169 253 (accept_3_3 11 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 169 253 (Polychromatic418967fa.accept_15_10_4_13_1_4506 10 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 169 253 (Polychromatic418967fa.accept_15_9_4_13_1_4482 9 169 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 169 253 (accept_3_3 8 169 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 169 253 (Polychromatic418967fa.accept_16_7_9_13_1_4948 7 169
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 169 253
  (Polychromatic418967fa.accept_9_6_7_1_1_145 6 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 169 253 (accept_3_3 5 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  169 253 (Polychromatic418967fa.accept_8_4_1_5_1_186 4 169 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 169 253 (Polychromatic418967fa.accept_9_3_7_1_1_143 3 169 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 169 253 (accept_3_3 2 169 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 169 253 (Polychromatic418967fa.accept_16_1_9_13_1_1822 1 169 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 169
  253))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 86 168 253
  (Eq.refl Bool.true) (allA_succ_of_accept 85 168 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 85 168 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 168 253
  (Polychromatic418967fa.accept_9_3_6_1_1_24 84 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 168 253 (accept_3_3 83 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 168 253 (Polychromatic418967fa.accept_26_4_12_19_1_15418 82 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 81 168 253 (Polychromatic418967fa.accept_10_1_8_3_1_947 81 168 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 168 253 (accept_3_3 80 168 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 168 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 79 168 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 168 253
  (Polychromatic418967fa.accept_20_18_8_13_1_6761 78 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 77 168 253 (accept_3_3 77 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 76 168 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 76 168 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 168 253 (Polychromatic418967fa.accept_9_3_6_1_1_24 75 168 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 168 253 (accept_3_3 74 168 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 168 253
  (Polychromatic418967fa.accept_25_23_18_3_1_15461 73 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 168 253 (Polychromatic418967fa.accept_13_7_12_6_1_1039 72 168 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 168 253 (accept_3_3 71 168 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 168 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 70 168 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 168 253
  (Polychromatic418967fa.accept_15_9_3_13_1_1686 69 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 168 253 (accept_3_3 68 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 168 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 67 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 168 253 (Polychromatic418967fa.accept_9_3_6_1_1_24 66 168 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 168 253 (accept_3_3 65 168 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 168 253 (Polychromatic418967fa.accept_19_7_16_6_1_4400 64 168 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 168 253
  (Polychromatic418967fa.accept_18_9_6_1_1_3687 63 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 168 253 (accept_3_3 62 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 168 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 61 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 168 253 (Polychromatic418967fa.accept_16_12_8_13_1_6073 60 168 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 168 253 (accept_3_3 59 168 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 168 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 58 168 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 168 253
  (Polychromatic418967fa.accept_9_3_6_1_1_24 57 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 168 253 (accept_3_3 56 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 168 253 (Polychromatic418967fa.accept_10_5_8_3_1_229 55 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 168 253 (Polychromatic418967fa.accept_13_2_12_6_1_2394 54 168 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 168 253 (accept_3_3 53 168 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 168 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 52 168 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 168 253
  (Polychromatic418967fa.accept_10_1_8_3_1_947 51 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 168 253 (accept_3_3 50 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 168 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 49 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 168 253 (Polychromatic418967fa.accept_9_3_6_1_1_24 48 168 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 168 253 (accept_3_3 47 168 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 168 253 (Polychromatic418967fa.accept_10_6_8_3_1_930 46 168 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 168 253
  (Polychromatic418967fa.accept_10_5_8_3_1_229 45 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 168 253 (accept_3_3 44 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 168 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 43 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 168 253 (Polychromatic418967fa.accept_15_12_3_13_1_4481 42 168 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 168 253 (accept_3_3 41 168 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 168 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 40 168 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 168 253
  (Polychromatic418967fa.accept_9_3_6_1_1_24 39 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 168 253 (accept_3_3 38 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 168 253 (Polychromatic418967fa.accept_16_5_8_13_1_2764 37 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 168 253 (Polychromatic418967fa.accept_10_6_8_3_1_930 36 168 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 168 253 (accept_3_3 35 168 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 168 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 34 168 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 168 253
  (Polychromatic418967fa.accept_13_7_12_6_1_1039 33 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 168 253 (accept_3_3 32 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 168 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 31 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 168 253 (Polychromatic418967fa.accept_9_3_6_1_1_24 30 168 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 168 253 (accept_3_3 29 168 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 168 253 (Polychromatic418967fa.accept_13_2_12_6_1_2394 28 168 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 168 253
  (Polychromatic418967fa.accept_15_12_3_13_1_4481 27 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 168 253 (accept_3_3 26 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 168 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 25 168 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 168 253 (Polychromatic418967fa.accept_15_9_3_13_1_1686 24 168
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 168 253 (accept_3_3 23 168
  253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 168 253
  (Polychromatic418967fa.accept_9_4_6_1_1_393 22 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 21 168 253 (Polychromatic418967fa.accept_9_3_6_1_1_24 21 168 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 168 253 (accept_3_3 20 168 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 19 168 253 (Polychromatic418967fa.accept_16_3_8_13_1_3867 19 168 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 168 253
  (Polychromatic418967fa.accept_13_5_12_6_1_508 18 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 168 253 (accept_3_3 17 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 168 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 16 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 168 253 (Polychromatic418967fa.accept_10_5_8_3_1_229 15 168 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 168 253 (accept_3_3 14 168 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 168 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 13 168 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 168 253
  (Polychromatic418967fa.accept_9_3_6_1_1_24 12 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 168 253 (accept_3_3 11 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 168 253 (Polychromatic418967fa.accept_13_10_12_6_1_991 10 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 168 253 (Polychromatic418967fa.accept_15_9_3_13_1_1686 9 168 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 168 253 (accept_3_3 8 168 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 168 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 7 168 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 168 253
  (Polychromatic418967fa.accept_10_6_8_3_1_930 6 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 168 253 (accept_3_3 5 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  168 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 4 168 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 168 253 (Polychromatic418967fa.accept_9_3_6_1_1_24 3 168 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 168 253 (accept_3_3 2 168 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 168 253 (Polychromatic418967fa.accept_10_1_8_3_1_947 1 168 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 168
  253)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 87 167 253
  (Eq.refl Bool.true) (allA_of_3_1 87 167 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 88 166 253 (Eq.refl
  Bool.true) (allA_succ_of_accept 87 166 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 87 166 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 166 253 (accept_3_3 86 166 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 85 166 253 (Polychromatic418967fa.accept_15_10_1_13_1_2609 85 166 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 166 253
  (Polychromatic418967fa.accept_9_3_4_1_1_22 84 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 166 253 (accept_3_3 83 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 166 253 (Polychromatic418967fa.accept_13_4_10_6_1_989 82 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 166 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 81 166 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 166 253 (accept_3_3 80 166 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 79 166 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 79 166 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 166 253
  (Polychromatic418967fa.accept_9_6_4_1_1_390 78 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 166 253 (accept_3_3 77 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 166 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 76 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 166 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 75 166 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 166 253 (accept_3_3 74 166 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 166 253 (Polychromatic418967fa.accept_7_3_5_1_1_72 73 166 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 166 253
  (Polychromatic418967fa.accept_15_12_1_13_1_3444 72 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 166 253 (accept_3_3 71 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 166 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 70 166 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 166 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 69 166 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 166 253 (accept_3_3 68 166 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 166 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 67
  166 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 166 253
  (Polychromatic418967fa.accept_7_3_5_1_1_72 66 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 166 253 (accept_3_3 65 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 166 253 (Polychromatic418967fa.accept_12_4_10_1_1_706 64 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 166 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 166 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 166 253 (accept_3_3 62 166 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 61 166 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 61 166 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 166 253
  (Polychromatic418967fa.accept_7_4_5_1_1_418 60 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 166 253 (accept_3_3 59 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 166 253 (Polychromatic418967fa.accept_10_8_6_3_1_1394 58 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 166 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 57 166 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 166 253 (accept_3_3 56 166 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 166 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 55 166 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 166 253
  (Polychromatic418967fa.accept_13_2_10_6_1_1676 54 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 166 253 (accept_3_3 53 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 166 253 (Polychromatic418967fa.accept_7_3_5_1_1_72 52 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 166 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 166 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 166 253 (accept_3_3 50 166 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 166 253 (Polychromatic418967fa.accept_10_9_6_3_1_545 49 166 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 166 253
  (Polychromatic418967fa.accept_7_6_5_1_1_416 48 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 166 253 (accept_3_3 47 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 166 253 (Polychromatic418967fa.accept_7_4_5_1_1_418 46 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 166 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 45 166 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 166 253 (accept_3_3 44 166 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 166 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 166 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 166 253
  (Polychromatic418967fa.accept_9_6_4_1_1_390 42 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 166 253 (accept_3_3 41 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 166 253 (Polychromatic418967fa.accept_12_4_10_1_1_706 40 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 166 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 166 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 166 253 (accept_3_3 38 166 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 166 253 (Polychromatic418967fa.accept_10_7_6_3_1_927 37 166 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 166 253
  (Polychromatic418967fa.accept_16_4_6_13_1_1874 36 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 166 253 (accept_3_3 35 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 166 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 34 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 166 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 33 166 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 166 253 (accept_3_3 32 166 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 166 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 166 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 166 253
  (Polychromatic418967fa.accept_9_3_4_1_1_22 30 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 166 253 (accept_3_3 29 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 166 253 (Polychromatic418967fa.accept_10_8_6_3_1_1394 28 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 166 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 166 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 166 253 (accept_3_3 26 166 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 166 253 (Polychromatic418967fa.accept_7_4_5_1_1_418 25 166 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 166 253
  (Polychromatic418967fa.accept_7_3_5_1_1_72 24 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 166 253 (accept_3_3 23 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 166 253 (Polychromatic418967fa.accept_13_9_10_6_1_1028 22 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 166 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 21 166 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 166 253 (accept_3_3 20 166 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 166 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 166 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 166 253
  (Polychromatic418967fa.accept_7_4_5_1_1_418 18 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 166 253 (accept_3_3 17 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 166 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 16 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 166 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 166 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 166 253 (accept_3_3 14 166 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 166 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 13 166 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 166 253
  (Polychromatic418967fa.accept_9_3_4_1_1_22 12 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 166 253 (accept_3_3 11 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 166 253 (Polychromatic418967fa.accept_7_3_5_1_1_72 10 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 166 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 9 166 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 166 253 (accept_3_3 8 166 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 166 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 166 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 166 253
  (Polychromatic418967fa.accept_7_6_5_1_1_416 6 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 166 253 (accept_3_3 5 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  166 253 (Polychromatic418967fa.accept_7_4_5_1_1_418 4 166 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 166 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 166 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 166 253 (accept_3_3 2 166 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 166 253 (Polychromatic418967fa.accept_19_1_14_6_1_1983 1 166 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 166
  253)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 89 165 253
  (Eq.refl Bool.true) (allA_succ_of_gcd 88 165 253 11 8 15 23 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 87 165 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 87 165 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 165 253 (accept_3_3 86 165 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 165 253 (Polychromatic418967fa.accept_9_4_3_1_1_154
  85 165 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 165 253
  (Polychromatic418967fa.accept_18_12_3_1_1_3685 84 165 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 165 253 (accept_3_3 83 165 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 165 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 82 165 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 165 253 (Polychromatic418967fa.accept_13_3_9_6_1_502 81 165 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 165 253 (accept_3_3 80 165 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 165 253 (Polychromatic418967fa.accept_9_7_3_1_1_386 79 165 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 165 253
  (Polychromatic418967fa.accept_9_6_3_1_1_155 78 165 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 77 165 253 11 7 15 23 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 76 165 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 76 165 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 165 253 (Polychromatic418967fa.accept_7_5_4_1_1_412
  75 165 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 165 253 (accept_3_3 74
  165 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 165 253
  (Polychromatic418967fa.accept_7_3_4_1_1_71 73 165 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 72 165 253 (Polychromatic418967fa.accept_10_2_5_3_1_1408 72 165 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 165 253 (accept_3_3 71 165 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 70 165 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 70 165 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 165 253 (Polychromatic418967fa.accept_9_6_3_1_1_155
  69 165 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 165 253 (accept_3_3 68
  165 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 165 253
  (Polychromatic418967fa.accept_9_4_3_1_1_154 67 165 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_gcd 66 165 253 11 6 15 23 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (allA_succ_of_accept 65 165 253 (accept_3_3 65 165 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 165 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 64 165 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 165 253 (Polychromatic418967fa.accept_12_3_9_1_1_290 63 165
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 165 253 (accept_3_3 62 165
  253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 165 253
  (Polychromatic418967fa.accept_7_5_4_1_1_412 61 165 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 60 165 253 (Polychromatic418967fa.accept_9_6_3_1_1_155 60 165 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 165 253 (accept_3_3 59 165 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 58 165 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 58 165 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 165 253 (Polychromatic418967fa.accept_10_7_5_3_1_542
  57 165 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 165 253 (accept_3_3 56
  165 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 55 165 253 11 5 15 23 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 54 165 253
  (Polychromatic418967fa.accept_7_5_4_1_1_412 54 165 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 165 253 (accept_3_3 53 165 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 165 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 52 165 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 165 253 (Polychromatic418967fa.accept_9_6_3_1_1_155 51 165 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 165 253 (accept_3_3 50 165 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 165 253 (Polychromatic418967fa.accept_9_4_3_1_1_154 49 165 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 165 253
  (Polychromatic418967fa.accept_10_8_5_3_1_543 48 165 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 165 253 (accept_3_3 47 165 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 165 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 46 165 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 165 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 45 165 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 165 253 11 4 15 23 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 165 253
  (Polychromatic418967fa.accept_9_7_3_1_1_386 43 165 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 42 165 253 (Polychromatic418967fa.accept_9_6_3_1_1_155 42 165 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 165 253 (accept_3_3 41 165 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 40 165 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 165 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 165 253 (Polychromatic418967fa.accept_12_3_9_1_1_290
  39 165 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 165 253 (accept_3_3 38
  165 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 165 253
  (Polychromatic418967fa.accept_10_7_5_3_1_542 37 165 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 36 165 253 (Polychromatic418967fa.accept_13_10_9_6_1_1026 36 165 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 165 253 (accept_3_3 35 165 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 34 165 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 34 165 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 165 253 11 3 15 23 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 165 253 (accept_3_3 32 165 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 165 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 31 165 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 165 253
  (Polychromatic418967fa.accept_13_4_9_6_1_2376 30 165 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 165 253 (accept_3_3 29 165 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 165 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 165 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 165 253 (Polychromatic418967fa.accept_10_7_5_3_1_542 27 165 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 165 253 (accept_3_3 26 165 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 165 253 (Polychromatic418967fa.accept_9_7_3_1_1_386 25 165 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 165 253
  (Polychromatic418967fa.accept_7_3_4_1_1_71 24 165 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 165 253 (accept_3_3 23 165 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22
  165 253 11 2 15 23 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 21 165 253 (Polychromatic418967fa.accept_19_2_13_6_1_1978 21 165 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 165 253 (accept_3_3 20 165 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 19 165 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 19 165 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 165 253 (Polychromatic418967fa.accept_10_8_5_3_1_543
  18 165 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 165 253 (accept_3_3 17
  165 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 165 253
  (Polychromatic418967fa.accept_6_4_3_1_1_57 16 165 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 15 165 253 (Polychromatic418967fa.accept_9_6_3_1_1_155 15 165 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 165 253 (accept_3_3 14 165 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 165 253 (Polychromatic418967fa.accept_9_4_3_1_1_154 13 165 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 165 253 (Polychromatic418967fa.accept_7_5_4_1_1_412
  12 165 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 11 165 253 11 1 15 23
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 10 165 253
  (Polychromatic418967fa.accept_6_4_3_1_1_57 10 165 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 9 165 253 (Polychromatic418967fa.accept_16_9_5_13_1_4972 9 165 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 165 253 (accept_3_3 8 165 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 7 165 253 (Polychromatic418967fa.accept_9_7_3_1_1_386 7 165 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 165 253 (Polychromatic418967fa.accept_9_6_3_1_1_155 6
  165 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 165 253 (accept_3_3 5 165
  253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 165 253 (Polychromatic418967fa.accept_6_4_3_1_1_57
  4 165 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 165 253
  (Polychromatic418967fa.accept_7_3_4_1_1_71 3 165 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 165 253 (accept_3_3 2 165 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  165 253 (Polychromatic418967fa.accept_13_1_9_6_1_146 1 165 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 165 253)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 90 164 253 (Eq.refl Bool.true) (allA_of_3_1 90 164 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 91 163 253 (Eq.refl Bool.true) (allA_succ_of_accept 90 163 253 (Polychromatic418967fa.accept_4_2_3_1_1_2
  90 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 163 253 (accept_3_3 89
  163 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 163 253
  (Polychromatic418967fa.accept_16_8_3_13_1_7295 88 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 87 163 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 87 163 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 163 253 (accept_3_3 86 163 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 85 163 253 (Polychromatic418967fa.accept_22_19_9_11_1_4271 85 163 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 163 253
  (Polychromatic418967fa.accept_20_4_3_13_1_8257 84 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 163 253 (accept_3_3 83 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 163 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 82 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 163 253 (Polychromatic418967fa.accept_16_1_3_13_1_2785 81 163 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 163 253 (accept_3_3 80 163 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 163 253 (Polychromatic418967fa.accept_13_1_7_6_1_142 79 163
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 163 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 78 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 163 253 (accept_3_3 77 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 163 253 (Polychromatic418967fa.accept_7_6_2_1_1_214 76 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 163 253 (Polychromatic418967fa.accept_19_18_11_6_1_5768 75 163 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 163 253 (accept_3_3 74 163 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 163 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 73 163 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 163 253
  (Polychromatic418967fa.accept_16_8_3_13_1_7295 72 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 163 253 (accept_3_3 71 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 163 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 70 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 163 253 (Polychromatic418967fa.accept_7_6_2_1_1_214 69 163 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 163 253 (accept_3_3 68 163 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 163 253 (Polychromatic418967fa.accept_25_17_13_3_1_15460 67 163 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 163 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 66 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 163 253 (accept_3_3 65 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 163 253 (Polychromatic418967fa.accept_13_12_7_6_1_1015 64 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 163 253 (Polychromatic418967fa.accept_16_15_3_13_1_2818 63 163 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 163 253 (accept_3_3 62 163 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 163 253 (Polychromatic418967fa.accept_13_9_7_6_1_1673 61 163
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 163 253
  (Polychromatic418967fa.accept_22_16_9_11_1_13814 60 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 59 163 253 (accept_3_3 59 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 58 163 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 58 163 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 163 253 (Polychromatic418967fa.accept_21_15_16_1_1_9474 57 163
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 163 253 (accept_3_3 56 163
  253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 163 253
  (Polychromatic418967fa.accept_7_6_2_1_1_214 55 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 54 163 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 163 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 163 253 (accept_3_3 53 163 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 52 163 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 52 163 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 163 253
  (Polychromatic418967fa.accept_13_12_7_6_1_1015 51 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 163 253 (accept_3_3 50 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 163 253 (Polychromatic418967fa.accept_16_1_3_13_1_2785 49 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 163 253 (Polychromatic418967fa.accept_7_6_2_1_1_214 48 163 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 163 253 (accept_3_3 47 163 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 163 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 46 163 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 163 253
  (Polychromatic418967fa.accept_7_3_2_1_1_225 45 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 163 253 (accept_3_3 44 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 163 253 (Polychromatic418967fa.accept_13_4_7_6_1_2359 43 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 163 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 163 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 163 253 (accept_3_3 41 163 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 163 253 (Polychromatic418967fa.accept_13_1_7_6_1_142 40 163 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 163 253
  (Polychromatic418967fa.accept_17_5_10_15_1_5574 39 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 163 253 (accept_3_3 38 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 163 253 (Polychromatic418967fa.accept_19_18_11_6_1_5768 37 163 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 163 253 (Polychromatic418967fa.accept_14_8_9_1_1_3313
  36 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 163 253 (accept_3_3 35
  163 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 163 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 34 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 33 163 253 (Polychromatic418967fa.accept_16_1_3_13_1_2785 33 163 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 163 253 (accept_3_3 32 163 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 31 163 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 31 163 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 163 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 30
  163 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 163 253 (accept_3_3 29
  163 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 163 253
  (Polychromatic418967fa.accept_20_8_3_13_1_2590 28 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 27 163 253 (Polychromatic418967fa.accept_7_6_2_1_1_214 27 163 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 163 253 (accept_3_3 26 163 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 25 163 253 (Polychromatic418967fa.accept_13_12_7_6_1_1015 25 163 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 163 253
  (Polychromatic418967fa.accept_7_3_2_1_1_225 24 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 163 253 (accept_3_3 23 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 163 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 163 253 (Polychromatic418967fa.accept_17_4_10_15_1_5444 21 163 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 163 253 (accept_3_3 20 163 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 163 253 (Polychromatic418967fa.accept_17_2_10_15_1_1238 19 163
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 163 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 18 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 163 253 (accept_3_3 17 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 163 253 (Polychromatic418967fa.accept_19_16_11_6_1_7149 16 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 163 253 (Polychromatic418967fa.accept_16_15_3_13_1_2818 15 163 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 163 253 (accept_3_3 14 163 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 163 253 (Polychromatic418967fa.accept_7_6_2_1_1_214 13 163 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 163 253
  (Polychromatic418967fa.accept_13_12_7_6_1_1015 12 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 163 253 (accept_3_3 11 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 163 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 163 253 (Polychromatic418967fa.accept_13_9_7_6_1_1673 9 163 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 163 253 (accept_3_3 8 163 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 163 253 (Polychromatic418967fa.accept_21_7_16_1_1_6298 7 163 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 163 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 6 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 163 253 (accept_3_3 5 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  163 253 (Polychromatic418967fa.accept_13_4_7_6_1_2359 4 163 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 163 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 3 163 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 163 253 (accept_3_3 2 163 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 163 253 (Polychromatic418967fa.accept_13_1_7_6_1_142 1 163 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 163
  253))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 92 162 253
  (Eq.refl Bool.true) (allA_succ_of_accept 91 162 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 91 162 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 162 253
  (Polychromatic418967fa.accept_19_14_10_6_1_4372 90 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 162 253 (accept_3_3 89 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 162 253 (Polychromatic418967fa.accept_19_12_10_6_1_8668 88 162 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 162 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 87
  162 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 162 253 (accept_3_3 86
  162 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 162 253
  (Polychromatic418967fa.accept_10_5_2_3_1_239 85 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 84 162 253 (Polychromatic418967fa.accept_24_12_18_13_1_13726 84 162 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 162 253 (accept_3_3 83 162 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 82 162 253 (Polychromatic418967fa.accept_21_19_15_1_1_6345 82 162 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 162 253
  (Polychromatic418967fa.accept_10_1_2_3_1_1910 81 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 162 253 (accept_3_3 80 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 162 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 79 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 162 253 (Polychromatic418967fa.accept_15_3_12_13_1_2549 78 162 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 162 253 (accept_3_3 77 162 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 162 253 (Polychromatic418967fa.accept_15_1_12_13_1_944 76 162
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 162 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 75 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 162 253 (accept_3_3 74 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 162 253 (Polychromatic418967fa.accept_19_16_10_6_1_11403 73 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 162 253 (Polychromatic418967fa.accept_14_2_8_1_1_1647 72 162 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 162 253 (accept_3_3 71 162 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 162 253 (Polychromatic418967fa.accept_15_10_12_13_1_2585 70
  162 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 162 253
  (Polychromatic418967fa.accept_16_5_2_13_1_1007 69 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 162 253 (accept_3_3 68 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 162 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 67 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 162 253 (Polychromatic418967fa.accept_19_9_10_6_1_4394 66 162 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 162 253 (accept_3_3 65 162 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 162 253 (Polychromatic418967fa.accept_22_20_8_11_1_12253 64
  162 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 162 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 63 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 162 253 (accept_3_3 62 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 162 253 (Polychromatic418967fa.accept_10_1_2_3_1_1910 61 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 162 253 (Polychromatic418967fa.accept_21_18_15_1_1_9470 60 162 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 162 253 (accept_3_3 59 162 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 162 253 (Polychromatic418967fa.accept_14_2_8_1_1_1647 58 162
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 162 253
  (Polychromatic418967fa.accept_17_6_9_15_1_3185 57 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 162 253 (accept_3_3 56 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 162 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 55 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 162 253 (Polychromatic418967fa.accept_19_16_10_6_1_11403 54 162 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 162 253 (accept_3_3 53 162 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 162 253 (Polychromatic418967fa.accept_17_1_9_15_1_3186 52 162
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 162 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 51 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 162 253 (accept_3_3 50 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 162 253 (Polychromatic418967fa.accept_14_7_8_1_1_1621 49 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 162 253 (Polychromatic418967fa.accept_15_3_12_13_1_2549 48 162 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 162 253 (accept_3_3 47 162 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 162 253 (Polychromatic418967fa.accept_15_1_12_13_1_944 46 162
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 162 253
  (Polychromatic418967fa.accept_10_5_2_3_1_239 45 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 162 253 (accept_3_3 44 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 162 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 162 253 (Polychromatic418967fa.accept_19_4_10_6_1_11380 42 162 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 162 253 (accept_3_3 41 162 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 162 253 (Polychromatic418967fa.accept_15_10_12_13_1_2585 40
  162 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 162 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 39 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 162 253 (accept_3_3 38 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 162 253 (Polychromatic418967fa.accept_14_9_8_1_1_2381 37 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 162 253 (Polychromatic418967fa.accept_22_14_8_11_1_2777 36 162 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 162 253 (accept_3_3 35 162 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 162 253 (Polychromatic418967fa.accept_19_15_10_6_1_7169 34 162
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 162 253
  (Polychromatic418967fa.accept_15_3_12_13_1_2549 33 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 162 253 (accept_3_3 32 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 162 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 162 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 162 253 (Polychromatic418967fa.accept_14_2_8_1_1_1647 30 162
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 162 253 (accept_3_3 29 162
  253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 162 253
  (Polychromatic418967fa.accept_19_9_10_6_1_4394 28 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 27 162 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 162 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 162 253 (accept_3_3 26 162 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 25 162 253 (Polychromatic418967fa.accept_10_5_2_3_1_239 25 162 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 162 253
  (Polychromatic418967fa.accept_17_7_9_15_1_8105 24 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 162 253 (accept_3_3 23 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 162 253 (Polychromatic418967fa.accept_29_22_17_21_1_15459 22 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 21 162 253 (Polychromatic418967fa.accept_10_1_2_3_1_1910 21 162 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 162 253 (accept_3_3 20 162 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 162 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 162 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 162 253
  (Polychromatic418967fa.accept_15_3_12_13_1_2549 18 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 17 162 253 (accept_3_3 17 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 16 162 253 (Polychromatic418967fa.accept_14_2_8_1_1_1647 16 162 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 162 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 162 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 162 253 (accept_3_3 14 162 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 162 253
  (Polychromatic418967fa.accept_19_13_10_6_1_7147 13 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 162 253 (Polychromatic418967fa.accept_19_12_10_6_1_8668 12 162 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 162 253 (accept_3_3 11 162 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 162 253 (Polychromatic418967fa.accept_15_10_12_13_1_2585 10
  162 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 162 253
  (Polychromatic418967fa.accept_14_9_8_1_1_2381 9 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 162 253 (accept_3_3 8 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  162 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 162 253 (Polychromatic418967fa.accept_17_6_9_15_1_3185 6 162 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 162 253 (accept_3_3 5 162 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 162 253 (Polychromatic418967fa.accept_19_4_10_6_1_11380 4 162
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 162 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 3 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 162 253 (accept_3_3 2 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  162 253 (Polychromatic418967fa.accept_10_1_2_3_1_1910 1 162 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 162
  253)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 93 161 253
  (Eq.refl Bool.true) (allA_of_3_1 93 161 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 94 160 253 (Eq.refl
  Bool.true) (allA_succ_of_accept 93 160 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 93 160 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 160 253 (accept_3_3 92 160 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 91 160 253 (Polychromatic418967fa.accept_14_7_6_1_1_1656 91 160 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 160 253
  (Polychromatic418967fa.accept_17_5_7_15_1_1230 90 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 160 253 (accept_3_3 89 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  88 160 253 (Polychromatic418967fa.accept_13_10_4_6_1_3224 88 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 160 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 87 160 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 160 253 (accept_3_3 86 160 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 85 160 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 85 160 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 160 253
  (Polychromatic418967fa.accept_9_3_7_1_1_143 84 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 160 253 (accept_3_3 83 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 160 253 (Polychromatic418967fa.accept_7_5_6_1_1_407 82 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 160 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 81 160 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 160 253 (accept_3_3 80 160 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 79 160 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 79 160 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 160 253
  (Polychromatic418967fa.accept_9_6_7_1_1_145 78 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 160 253 (accept_3_3 77 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 160 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 76 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 160 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 75 160 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 160 253 (accept_3_3 74 160 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 160 253 (Polychromatic418967fa.accept_17_5_7_15_1_1230 73 160 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 160 253
  (Polychromatic418967fa.accept_7_2_6_1_1_73 72 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 160 253 (accept_3_3 71 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 160 253 (Polychromatic418967fa.accept_12_10_4_1_1_1843 70 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 160 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 69 160 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 160 253 (accept_3_3 68 160 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 160 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 67 160 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 160 253
  (Polychromatic418967fa.accept_9_3_7_1_1_143 66 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 160 253 (accept_3_3 65 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 160 253 (Polychromatic418967fa.accept_15_4_10_13_1_2565 64 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 160 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 63 160 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 160 253 (accept_3_3 62 160 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 61 160 253 (Polychromatic418967fa.accept_7_5_6_1_1_407 61 160 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 160 253
  (Polychromatic418967fa.accept_9_6_7_1_1_145 60 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 160 253 (accept_3_3 59 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 160 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 58 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 160 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 57 160 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 160 253 (accept_3_3 56 160 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 160 253 (Polychromatic418967fa.accept_19_17_8_6_1_7146 55 160 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 160 253
  (Polychromatic418967fa.accept_7_5_6_1_1_407 54 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 160 253 (accept_3_3 53 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 160 253 (Polychromatic418967fa.accept_19_14_8_6_1_981 52 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 160 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 51 160 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 160 253 (accept_3_3 50 160 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 160 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 49 160 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 160 253
  (Polychromatic418967fa.accept_9_3_7_1_1_143 48 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 160 253 (accept_3_3 47 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 160 253 (Polychromatic418967fa.accept_12_10_4_1_1_1843 46 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 160 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 45 160 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 160 253 (accept_3_3 44 160 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 160 253 (Polychromatic418967fa.accept_17_9_7_15_1_4346 43 160 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 160 253
  (Polychromatic418967fa.accept_9_6_7_1_1_145 42 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 160 253 (accept_3_3 41 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 160 253 (Polychromatic418967fa.accept_7_5_6_1_1_407 40 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 160 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 39 160 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 160 253 (accept_3_3 38 160 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 160 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 37 160 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 160 253
  (Polychromatic418967fa.accept_13_10_4_6_1_3224 36 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 160 253 (accept_3_3 35 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 160 253 (Polychromatic418967fa.accept_12_10_4_1_1_1843 34 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 160 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 33 160 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 160 253 (accept_3_3 32 160 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 160 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 31 160 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 160 253
  (Polychromatic418967fa.accept_7_2_6_1_1_73 30 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 160 253 (accept_3_3 29 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 160 253 (Polychromatic418967fa.accept_13_2_4_6_1_2356 28 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 160 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 27 160 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 160 253 (accept_3_3 26 160 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 160 253 (Polychromatic418967fa.accept_18_7_16_1_1_4951 25 160 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 160 253
  (Polychromatic418967fa.accept_9_6_7_1_1_145 24 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 160 253 (accept_3_3 23 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 160 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 22 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 160 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 21 160 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 160 253 (accept_3_3 20 160 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 160 253 (Polychromatic418967fa.accept_7_5_6_1_1_407 19 160 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 160 253
  (Polychromatic418967fa.accept_13_5_4_6_1_2371 18 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 160 253 (accept_3_3 17 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 160 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 16 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 160 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 15 160 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 160 253 (accept_3_3 14 160 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 160 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 13 160 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 160 253
  (Polychromatic418967fa.accept_7_5_6_1_1_407 12 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 160 253 (accept_3_3 11 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 160 253 (Polychromatic418967fa.accept_12_10_4_1_1_1843 10 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 160 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 9 160 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 160 253 (accept_3_3 8 160 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 160 253 (Polychromatic418967fa.accept_13_7_4_6_1_3221 7 160 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 160 253
  (Polychromatic418967fa.accept_9_6_7_1_1_145 6 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 160 253 (accept_3_3 5 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  160 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 4 160 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 160 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 3 160 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 160 253 (accept_3_3 2 160 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 160 253 (Polychromatic418967fa.accept_15_1_10_13_1_939 1 160 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 160
  253)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 95 159
  253 (Eq.refl Bool.true) (allA_succ_of_accept 94 159 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 94 159 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 159 253
  (Polychromatic418967fa.accept_9_3_6_1_1_24 93 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 159 253 (accept_3_3 92 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 159 253 (Polychromatic418967fa.accept_21_7_12_1_1_952 91 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 159 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 90 159 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 159 253 (accept_3_3 89 159 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 88 159 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 88 159 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 159 253
  (Polychromatic418967fa.accept_7_3_5_1_1_72 87 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 159 253 (accept_3_3 86 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 159 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 85 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 159 253 (Polychromatic418967fa.accept_9_3_6_1_1_24 84 159 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 159 253 (accept_3_3 83 159 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 82 159 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 82 159 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 159 253
  (Polychromatic418967fa.accept_7_4_5_1_1_418 81 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 159 253 (accept_3_3 80 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 159 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 79 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 159 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 159 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 159 253 (accept_3_3 77 159 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 159 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 76 159 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 159 253
  (Polychromatic418967fa.accept_9_3_6_1_1_24 75 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 159 253 (accept_3_3 74 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 159 253 (Polychromatic418967fa.accept_7_3_5_1_1_72 73 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 159 253 (Polychromatic418967fa.accept_20_12_19_13_1_6776 72 159 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 159 253 (accept_3_3 71 159 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 159 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 70 159 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 159 253
  (Polychromatic418967fa.accept_7_6_5_1_1_416 69 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 159 253 (accept_3_3 68 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 159 253 (Polychromatic418967fa.accept_7_4_5_1_1_418 67 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 159 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 159 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 159 253 (accept_3_3 65 159 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 159 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 64 159 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 159 253
  (Polychromatic418967fa.accept_15_3_9_13_1_1681 63 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 159 253 (accept_3_3 62 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 159 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 61 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 159 253 (Polychromatic418967fa.accept_7_4_5_1_1_418 60 159 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 159 253 (accept_3_3 59 159 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 159 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 58 159 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 159 253
  (Polychromatic418967fa.accept_9_3_6_1_1_24 57 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 159 253 (accept_3_3 56 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 159 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 55 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 159 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 159 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 159 253 (accept_3_3 53 159 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 159 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 52 159 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 159 253
  (Polychromatic418967fa.accept_16_3_15_13_1_2825 51 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 159 253 (accept_3_3 50 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 159 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 49 159 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 159 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 48 159 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 159 253 (accept_3_3 47 159 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 159 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 46
  159 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 159 253
  (Polychromatic418967fa.accept_7_3_5_1_1_72 45 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 159 253 (accept_3_3 44 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 159 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 43 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 159 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 159 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 159 253 (accept_3_3 41 159 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 159 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 159 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 159 253
  (Polychromatic418967fa.accept_7_4_5_1_1_418 39 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 159 253 (accept_3_3 38 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 159 253 (Polychromatic418967fa.accept_15_7_9_13_1_3451 37 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 159 253 (Polychromatic418967fa.accept_10_6_9_3_1_935 36 159 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 159 253 (accept_3_3 35 159 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 159 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 159 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 159 253
  (Polychromatic418967fa.accept_12_9_3_1_1_303 33 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 159 253 (accept_3_3 32 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 159 253 (Polychromatic418967fa.accept_7_3_5_1_1_72 31 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 159 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 159 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 159 253 (accept_3_3 29 159 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 159 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 159 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 159 253
  (Polychromatic418967fa.accept_7_6_5_1_1_416 27 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 159 253 (accept_3_3 26 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 159 253 (Polychromatic418967fa.accept_7_4_5_1_1_418 25 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 159 253 (Polychromatic418967fa.accept_7_3_5_1_1_72 24 159 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 159 253 (accept_3_3 23 159 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 159 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 159 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 159 253
  (Polychromatic418967fa.accept_9_3_6_1_1_24 21 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 159 253 (accept_3_3 20 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 159 253 (Polychromatic418967fa.accept_15_4_9_13_1_2582 19 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 159 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 159 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 159 253 (accept_3_3 17 159 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 159 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 159 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 159 253
  (Polychromatic418967fa.accept_21_15_12_1_1_9491 15 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 14 159 253 (accept_3_3 14 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 13 159 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 13 159 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 159 253 (Polychromatic418967fa.accept_9_3_6_1_1_24 12 159 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 159 253 (accept_3_3 11 159 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 159 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 10
  159 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 159 253
  (Polychromatic418967fa.accept_12_9_3_1_1_303 9 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 159 253 (accept_3_3 8 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  159 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 7 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 159 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 159 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 159 253 (accept_3_3 5 159 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 159 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 159 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 159 253
  (Polychromatic418967fa.accept_7_3_5_1_1_72 3 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 159 253 (accept_3_3 2 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  159 253 (Polychromatic418967fa.accept_13_1_3_6_1_158 1 159 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 159
  253))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 96 158
  253 (Eq.refl Bool.true) (allA_of_3_1 96 158 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 97 157 253
  (Eq.refl Bool.true) (allA_succ_of_accept 96 157 253 (Polychromatic418967fa.accept_7_5_3_1_1_424 96 157 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 157 253 (accept_3_3 95 157 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 157 253 (Polychromatic418967fa.accept_10_4_7_3_1_54 94 157 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 157 253
  (Polychromatic418967fa.accept_7_2_3_1_1_10 93 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 157 253 (accept_3_3 92 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 157 253 (Polychromatic418967fa.accept_19_15_5_6_1_5760 91 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 157 253 (Polychromatic418967fa.accept_19_14_5_6_1_12685 90 157 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 157 253 (accept_3_3 89 157 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 157 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 88 157 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 157 253
  (Polychromatic418967fa.accept_9_6_4_1_1_390 87 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 157 253 (accept_3_3 86 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 157 253 (Polychromatic418967fa.accept_10_5_7_3_1_561 85 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 157 253 (Polychromatic418967fa.accept_9_3_4_1_1_22 84 157 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 157 253 (accept_3_3 83 157 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 82 157 253 (Polychromatic418967fa.accept_7_5_3_1_1_424 82 157 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 157 253
  (Polychromatic418967fa.accept_7_4_3_1_1_87 81 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 157 253 (accept_3_3 80 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 157 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 79 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 157 253 (Polychromatic418967fa.accept_9_6_4_1_1_390 78 157 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 157 253 (accept_3_3 77 157 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 157 253 (Polychromatic418967fa.accept_10_6_7_3_1_547 76 157 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 157 253
  (Polychromatic418967fa.accept_7_5_3_1_1_424 75 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 157 253 (accept_3_3 74 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 157 253 (Polychromatic418967fa.accept_13_8_1_6_1_997 73 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 157 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 72 157 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 157 253 (accept_3_3 71 157 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 70 157 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 70 157 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 157 253
  (Polychromatic418967fa.accept_9_6_4_1_1_390 69 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 157 253 (accept_3_3 68 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 157 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 67 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 157 253 (Polychromatic418967fa.accept_9_3_4_1_1_22 66 157 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 157 253 (accept_3_3 65 157 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 157 253 (Polychromatic418967fa.accept_10_4_7_3_1_54 64 157 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 157 253
  (Polychromatic418967fa.accept_22_19_3_11_1_10752 63 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 157 253 (accept_3_3 62 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 157 253 (Polychromatic418967fa.accept_7_5_3_1_1_424 61 157 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 157 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 60 157 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 157 253 (accept_3_3 59 157 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 157 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 58
  157 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 157 253
  (Polychromatic418967fa.accept_9_3_4_1_1_22 57 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 157 253 (accept_3_3 56 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 157 253 (Polychromatic418967fa.accept_10_5_7_3_1_561 55 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 157 253 (Polychromatic418967fa.accept_7_5_3_1_1_424 54 157 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 157 253 (accept_3_3 53 157 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 157 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 52 157 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 157 253
  (Polychromatic418967fa.accept_7_2_3_1_1_10 51 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 157 253 (accept_3_3 50 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 157 253 (Polychromatic418967fa.accept_19_11_5_6_1_7183 49 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 157 253 (Polychromatic418967fa.accept_9_3_4_1_1_22 48 157 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 157 253 (accept_3_3 47 157 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 157 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 46 157 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 157 253
  (Polychromatic418967fa.accept_10_5_7_3_1_561 45 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 157 253 (accept_3_3 44 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 157 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 43 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 157 253 (Polychromatic418967fa.accept_9_6_4_1_1_390 42 157 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 157 253 (accept_3_3 41 157 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 157 253 (Polychromatic418967fa.accept_7_5_3_1_1_424 40 157 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 157 253
  (Polychromatic418967fa.accept_7_4_3_1_1_87 39 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 157 253 (accept_3_3 38 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 157 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 37 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 157 253 (Polychromatic418967fa.accept_10_6_7_3_1_547 36 157 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 157 253 (accept_3_3 35 157 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 157 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 34 157 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 157 253
  (Polychromatic418967fa.accept_7_5_3_1_1_424 33 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 157 253 (accept_3_3 32 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 157 253 (Polychromatic418967fa.accept_13_5_1_6_1_2367 31 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 157 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 30 157 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 157 253 (accept_3_3 29 157 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 157 253 (Polychromatic418967fa.accept_13_2_1_6_1_2365 28 157 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 157 253
  (Polychromatic418967fa.accept_17_10_4_15_1_2165 27 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 157 253 (accept_3_3 26 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 157 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 25 157 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 157 253 (Polychromatic418967fa.accept_9_6_4_1_1_390 24 157 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 157 253 (accept_3_3 23 157 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 157 253 (Polychromatic418967fa.accept_13_9_1_6_1_510
  22 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 157 253
  (Polychromatic418967fa.accept_9_3_4_1_1_22 21 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 157 253 (accept_3_3 20 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 157 253 (Polychromatic418967fa.accept_7_5_3_1_1_424 19 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 157 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 18 157 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 157 253 (accept_3_3 17 157 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 157 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 16 157 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 157 253
  (Polychromatic418967fa.accept_9_6_4_1_1_390 15 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 157 253 (accept_3_3 14 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 157 253 (Polychromatic418967fa.accept_21_13_10_1_1_6292 13 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 157 253 (Polychromatic418967fa.accept_7_5_3_1_1_424 12 157 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 157 253 (accept_3_3 11 157 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 157 253 (Polychromatic418967fa.accept_17_10_4_15_1_2165 10 157 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 157 253
  (Polychromatic418967fa.accept_7_2_3_1_1_10 9 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 157 253 (accept_3_3 8 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  157 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 7 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 157 253 (Polychromatic418967fa.accept_9_6_4_1_1_390 6 157 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 157 253 (accept_3_3 5 157 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 157 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 4 157 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 157 253
  (Polychromatic418967fa.accept_9_3_4_1_1_22 3 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 157 253 (accept_3_3 2 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  157 253 (Polychromatic418967fa.accept_19_1_5_6_1_5811 1 157 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 157
  253))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 98
  156 253 (Eq.refl Bool.true) (allA_succ_of_accept 97 156 253 (Polychromatic418967fa.accept_7_6_2_1_1_214 97 156 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 156 253
  (Polychromatic418967fa.accept_9_6_3_1_1_155 96 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 156 253 (accept_3_3 95 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  94 156 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 94 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 156 253 (Polychromatic418967fa.accept_18_3_12_1_1_3787 93 156 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 156 253 (accept_3_3 92 156 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 156 253 (Polychromatic418967fa.accept_19_15_4_6_1_8666 91 156
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 156 253
  (Polychromatic418967fa.accept_7_6_2_1_1_214 90 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 156 253 (accept_3_3 89 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  88 156 253 (Polychromatic418967fa.accept_9_7_3_1_1_386 88 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 156 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 87 156 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 156 253 (accept_3_3 86 156 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 85 156 253 (Polychromatic418967fa.accept_9_4_3_1_1_154 85 156 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 156 253
  (Polychromatic418967fa.accept_16_4_12_13_1_990 84 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 156 253 (accept_3_3 83 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 156 253 (Polychromatic418967fa.accept_15_7_6_13_1_936 82 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 156 253 (Polychromatic418967fa.accept_8_1_4_5_1_48 81 156 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 156 253 (accept_3_3 80 156 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 79 156 253 (Polychromatic418967fa.accept_9_7_3_1_1_386 79 156 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 156 253
  (Polychromatic418967fa.accept_9_6_3_1_1_155 78 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 156 253 (accept_3_3 77 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 156 253 (Polychromatic418967fa.accept_7_6_2_1_1_214 76 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 156 253 (Polychromatic418967fa.accept_18_3_12_1_1_3787 75 156 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 156 253 (accept_3_3 74 156 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 156 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 73 156 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 156 253
  (Polychromatic418967fa.accept_16_8_12_13_1_3851 72 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 156 253 (accept_3_3 71 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 156 253 (Polychromatic418967fa.accept_9_7_3_1_1_386 70 156 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 156 253 (Polychromatic418967fa.accept_7_6_2_1_1_214 69 156 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 156 253 (accept_3_3 68 156 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 156 253 (Polychromatic418967fa.accept_9_4_3_1_1_154
  67 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 156 253
  (Polychromatic418967fa.accept_7_3_2_1_1_225 66 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 156 253 (accept_3_3 65 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 156 253 (Polychromatic418967fa.accept_14_8_2_1_1_1652 64 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 156 253 (Polychromatic418967fa.accept_16_15_12_13_1_1045 63 156 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 156 253 (accept_3_3 62 156 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 156 253 (Polychromatic418967fa.accept_9_7_3_1_1_386 61 156 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 156 253
  (Polychromatic418967fa.accept_9_6_3_1_1_155 60 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 156 253 (accept_3_3 59 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 156 253 (Polychromatic418967fa.accept_9_4_3_1_1_154 58 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 156 253 (Polychromatic418967fa.accept_8_1_4_5_1_48 57 156 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 156 253 (accept_3_3 56 156 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 156 253 (Polychromatic418967fa.accept_7_6_2_1_1_214 55 156 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 156 253
  (Polychromatic418967fa.accept_21_12_9_1_1_9528 54 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 156 253 (accept_3_3 53 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 156 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 52 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 156 253 (Polychromatic418967fa.accept_9_6_3_1_1_155 51 156 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 156 253 (accept_3_3 50 156 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 156 253 (Polychromatic418967fa.accept_8_1_4_5_1_48 49 156 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 156 253
  (Polychromatic418967fa.accept_7_6_2_1_1_214 48 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 156 253 (accept_3_3 47 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 156 253 (Polychromatic418967fa.accept_17_12_3_15_1_5476 46 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 156 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 45 156 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 156 253 (accept_3_3 44 156 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 156 253 (Polychromatic418967fa.accept_9_7_3_1_1_386 43 156 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 156 253
  (Polychromatic418967fa.accept_9_6_3_1_1_155 42 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 156 253 (accept_3_3 41 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 156 253 (Polychromatic418967fa.accept_9_4_3_1_1_154 40 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 156 253 (Polychromatic418967fa.accept_10_9_6_3_1_545 39 156 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 156 253 (accept_3_3 38 156 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 156 253 (Polychromatic418967fa.accept_10_7_6_3_1_927 37 156
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 156 253
  (Polychromatic418967fa.accept_14_8_2_1_1_1652 36 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 156 253 (accept_3_3 35 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 156 253 (Polychromatic418967fa.accept_7_6_2_1_1_214 34 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 156 253 (Polychromatic418967fa.accept_8_1_4_5_1_48 33 156 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 156 253 (accept_3_3 32 156 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 156 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 31 156 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 156 253
  (Polychromatic418967fa.accept_22_8_2_11_1_7464 30 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 156 253 (accept_3_3 29 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 156 253 (Polychromatic418967fa.accept_10_8_6_3_1_1394 28 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 156 253 (Polychromatic418967fa.accept_7_6_2_1_1_214 27 156 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 156 253 (accept_3_3 26 156 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 156 253 (Polychromatic418967fa.accept_8_1_4_5_1_48 25 156 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 156 253
  (Polychromatic418967fa.accept_7_3_2_1_1_225 24 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 156 253 (accept_3_3 23 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 156 253 (Polychromatic418967fa.accept_9_4_3_1_1_154 22 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 156 253 (Polychromatic418967fa.accept_18_3_12_1_1_3787 21 156 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 156 253 (accept_3_3 20 156 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 156 253 (Polychromatic418967fa.accept_10_9_6_3_1_545 19 156
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 156 253
  (Polychromatic418967fa.accept_10_8_6_3_1_1394 18 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 156 253 (accept_3_3 17 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 156 253 (Polychromatic418967fa.accept_9_7_3_1_1_386 16 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 156 253 (Polychromatic418967fa.accept_9_6_3_1_1_155 15 156 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 156 253 (accept_3_3 14 156 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 156 253 (Polychromatic418967fa.accept_7_6_2_1_1_214 13 156 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 156 253
  (Polychromatic418967fa.accept_17_12_3_15_1_5476 12 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 156 253 (accept_3_3 11 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 156 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 10 156 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 156 253 (Polychromatic418967fa.accept_8_1_4_5_1_48 9 156 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 156 253 (accept_3_3 8 156 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 156 253 (Polychromatic418967fa.accept_9_7_3_1_1_386 7
  156 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 156 253
  (Polychromatic418967fa.accept_7_6_2_1_1_214 6 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 156 253 (accept_3_3 5 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  156 253 (Polychromatic418967fa.accept_9_4_3_1_1_154 4 156 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 156 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 3 156 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 156 253 (accept_3_3 2 156 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 156 253 (Polychromatic418967fa.accept_8_1_4_5_1_48 1 156 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 156
  253)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ' 99
  155 253 (Eq.refl Bool.true) (allA_of_3_1 99 155 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 100 154 253
  (Eq.refl Bool.true) (allA_succ_of_gcd 99 154 253 11 9 14 23 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 98 154 253 (accept_3_3 98 154 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 97 154 253 (Polychromatic418967fa.accept_10_7_4_3_1_560 97 154 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 154 253
  (Polychromatic418967fa.accept_13_5_11_6_1_505 96 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 154 253 (accept_3_3 95 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  94 154 253 (Polychromatic418967fa.accept_16_14_10_13_1_2768 94 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 93 154 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 93 154 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 154 253 (accept_3_3 92 154 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 154 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 91 154 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 154 253
  (Polychromatic418967fa.accept_21_6_7_1_1_4737 90 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 154 253 (accept_3_3 89 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 88
  154 253 11 8 14 23 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (allA_succ_of_accept 87 154 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 87 154 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 154 253 (accept_3_3 86 154 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 85 154 253 (Polychromatic418967fa.accept_15_10_4_13_1_4506 85 154 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 154 253
  (Polychromatic418967fa.accept_15_9_4_13_1_4482 84 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 154 253 (accept_3_3 83 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 154 253 (Polychromatic418967fa.accept_13_4_11_6_1_1033 82 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 154 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 81 154 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 154 253 (accept_3_3 80 154 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 79 154 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 79 154 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 154 253
  (Polychromatic418967fa.accept_16_14_10_13_1_2768 78 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 77 154 253 11 7 14 23 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 76 154 253 (Polychromatic418967fa.accept_12_4_10_1_1_706 76 154 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 154 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 75 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 154 253 (accept_3_3 74 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 154 253 (Polychromatic418967fa.accept_13_8_11_6_1_1035 73 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 154 253 (Polychromatic418967fa.accept_19_15_2_6_1_7179 72 154 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 154 253 (accept_3_3 71 154 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 154 253 (Polychromatic418967fa.accept_13_5_11_6_1_505 70 154
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 154 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 69 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 154 253 (accept_3_3 68 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 154 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 67 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 66 154 253 11 6 14 23 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 65 154 253 (accept_3_3 65 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 154 253 (Polychromatic418967fa.accept_12_4_10_1_1_706 64 154 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 154 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 154 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 154 253 (accept_3_3 62 154 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 154 253 (Polychromatic418967fa.accept_19_4_2_6_1_7181
  61 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 154 253
  (Polychromatic418967fa.accept_13_8_11_6_1_1035 60 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 154 253 (accept_3_3 59 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 154 253 (Polychromatic418967fa.accept_19_1_2_6_1_4411 58 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 154 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 57 154 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 154 253 (accept_3_3 56 154 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_gcd 55 154 253 11 5 14 23 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 54 154 253 (Polychromatic418967fa.accept_15_9_4_13_1_4482 54 154
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 154 253 (accept_3_3 53 154
  253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 154 253
  (Polychromatic418967fa.accept_12_4_10_1_1_706 52 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 51 154 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 154 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 154 253 (accept_3_3 50 154 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 49 154 253 (Polychromatic418967fa.accept_10_9_4_3_1_539 49 154 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 154 253
  (Polychromatic418967fa.accept_19_10_2_6_1_5731 48 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 154 253 (accept_3_3 47 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 154 253 (Polychromatic418967fa.accept_16_14_10_13_1_2768 46 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 45 154 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 45 154 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 154 253 11 4 14 23 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 154 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 43 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 42 154 253 (Polychromatic418967fa.accept_19_4_2_6_1_7181 42 154 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 154 253 (accept_3_3 41 154 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 40 154 253 (Polychromatic418967fa.accept_12_4_10_1_1_706 40 154 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 154 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 39 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 154 253 (accept_3_3 38 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 154 253 (Polychromatic418967fa.accept_10_7_4_3_1_560 37 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 154 253 (Polychromatic418967fa.accept_15_6_4_13_1_403 36 154 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 154 253 (accept_3_3 35 154 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 154 253 (Polychromatic418967fa.accept_13_8_11_6_1_1035 34 154
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 154 253 11 3 14 23 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 154 253 (accept_3_3 32
  154 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 154 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 31 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 30 154 253 (Polychromatic418967fa.accept_13_4_11_6_1_1033 30 154 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 154 253 (accept_3_3 29 154 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 28 154 253 (Polychromatic418967fa.accept_12_4_10_1_1_706 28 154 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 154 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 27 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 154 253 (accept_3_3 26 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 154 253 (Polychromatic418967fa.accept_15_10_4_13_1_4506 25 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 154 253 (Polychromatic418967fa.accept_15_9_4_13_1_4482 24 154 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 154 253 (accept_3_3 23 154 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 154 253 11 2 14 23 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 154 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 21
  154 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 154 253 (accept_3_3 20
  154 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 154 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 19 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 18 154 253 (Polychromatic418967fa.accept_13_5_11_6_1_505 18 154 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 154 253 (accept_3_3 17 154 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 16 154 253 (Polychromatic418967fa.accept_12_4_10_1_1_706 16 154 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 154 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 15 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 154 253 (accept_3_3 14 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 154 253 (Polychromatic418967fa.accept_18_13_10_1_1_9025 13 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 154 253 (Polychromatic418967fa.accept_16_12_10_13_1_1042 12 154 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 11 154 253 11 1 14 23 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 10 154 253
  (Polychromatic418967fa.accept_15_10_4_13_1_4506 10 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 154 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 9 154 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 154 253 (accept_3_3 8 154 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 154 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 154 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 154 253
  (Polychromatic418967fa.accept_15_6_4_13_1_403 6 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 154 253 (accept_3_3 5 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  154 253 (Polychromatic418967fa.accept_12_4_10_1_1_706 4 154 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 154 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 154 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 154 253 (accept_3_3 2 154 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 154 253 (Polychromatic418967fa.accept_19_1_2_6_1_4411 1 154 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 154
  253)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  101 153 253 (Eq.refl Bool.true) (allA_succ_of_accept 100 153 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 100 153
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 153 253
  (Polychromatic418967fa.accept_12_3_9_1_1_290 99 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 153 253 (accept_3_3 98 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 153 253 (Polychromatic418967fa.accept_16_1_9_13_1_1822 97 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 153 253 (Polychromatic418967fa.accept_7_5_6_1_1_407 96 153 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 153 253 (accept_3_3 95 153 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 94 153 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 94 153 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 153 253
  (Polychromatic418967fa.accept_7_2_6_1_1_73 93 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 153 253 (accept_3_3 92 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 153 253 (Polychromatic418967fa.accept_14_7_13_1_1_922 91 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 153 253 (Polychromatic418967fa.accept_13_12_10_6_1_3212 90 153 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 153 253 (accept_3_3 89 153 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 153 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 88 153 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 153 253
  (Polychromatic418967fa.accept_12_3_9_1_1_290 87 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 153 253 (accept_3_3 86 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 153 253 (Polychromatic418967fa.accept_15_10_3_13_1_4480 85 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 153 253 (Polychromatic418967fa.accept_8_4_1_5_1_186 84 153 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 153 253 (accept_3_3 83 153 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 82 153 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 82 153 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 153 253
  (Polychromatic418967fa.accept_13_3_10_6_1_2382 81 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 153 253 (accept_3_3 80 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 153 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 79 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 153 253 (Polychromatic418967fa.accept_18_6_9_1_1_3769 78 153 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 153 253 (accept_3_3 77 153 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 153 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 76 153 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 153 253
  (Polychromatic418967fa.accept_7_5_6_1_1_407 75 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 153 253 (accept_3_3 74 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 153 253 (Polychromatic418967fa.accept_22_7_21_11_1_10746 73 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 153 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 72 153 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 153 253 (accept_3_3 71 153 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 153 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 70 153 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 153 253
  (Polychromatic418967fa.accept_13_4_10_6_1_989 69 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 153 253 (accept_3_3 68 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 153 253 (Polychromatic418967fa.accept_13_2_10_6_1_1676 67 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 153 253 (Polychromatic418967fa.accept_21_3_6_1_1_4709 66 153 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 153 253 (accept_3_3 65 153 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 153 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 64 153 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 153 253
  (Polychromatic418967fa.accept_12_3_9_1_1_290 63 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 153 253 (accept_3_3 62 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 153 253 (Polychromatic418967fa.accept_7_5_6_1_1_407 61 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 153 253 (Polychromatic418967fa.accept_8_4_1_5_1_186 60 153 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 153 253 (accept_3_3 59 153 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 153 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 58 153 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 153 253
  (Polychromatic418967fa.accept_13_5_10_6_1_2361 57 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 153 253 (accept_3_3 56 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 153 253 (Polychromatic418967fa.accept_13_3_10_6_1_2382 55 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 153 253 (Polychromatic418967fa.accept_7_5_6_1_1_407 54 153 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 153 253 (accept_3_3 53 153 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 153 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 52 153 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 153 253
  (Polychromatic418967fa.accept_7_2_6_1_1_73 51 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 153 253 (accept_3_3 50 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 153 253 (Polychromatic418967fa.accept_14_7_13_1_1_922 49 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 153 253 (Polychromatic418967fa.accept_13_9_10_6_1_1028 48 153 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 153 253 (accept_3_3 47 153 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 153 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 46 153 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 153 253
  (Polychromatic418967fa.accept_19_7_1_6_1_11374 45 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 153 253 (accept_3_3 44 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 153 253 (Polychromatic418967fa.accept_13_4_10_6_1_989 43 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 153 253 (Polychromatic418967fa.accept_13_3_10_6_1_2382 42 153 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 153 253 (accept_3_3 41 153 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 153 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 153 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 153 253
  (Polychromatic418967fa.accept_12_3_9_1_1_290 39 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 153 253 (accept_3_3 38 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 153 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 37 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 153 253 (Polychromatic418967fa.accept_8_4_1_5_1_186 36 153 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 153 253 (accept_3_3 35 153 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 153 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 34 153 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 153 253
  (Polychromatic418967fa.accept_7_5_6_1_1_407 33 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 153 253 (accept_3_3 32 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 153 253 (Polychromatic418967fa.accept_13_5_10_6_1_2361 31 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 153 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 30 153 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 153 253 (accept_3_3 29 153 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 153 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 153 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 153 253
  (Polychromatic418967fa.accept_12_3_9_1_1_290 27 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 153 253 (accept_3_3 26 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 153 253 (Polychromatic418967fa.accept_13_12_10_6_1_3212 25 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 153 253 (Polychromatic418967fa.accept_15_9_3_13_1_1686 24 153 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 153 253 (accept_3_3 23 153 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 153 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 22 153 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 153 253
  (Polychromatic418967fa.accept_14_7_13_1_1_922 21 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 153 253 (accept_3_3 20 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 153 253 (Polychromatic418967fa.accept_7_5_6_1_1_407 19 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 153 253 (Polychromatic418967fa.accept_13_5_10_6_1_2361 18 153 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 153 253 (accept_3_3 17 153 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 153 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 153 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 153 253
  (Polychromatic418967fa.accept_12_3_9_1_1_290 15 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 153 253 (accept_3_3 14 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 153 253 (Polychromatic418967fa.accept_29_13_8_21_1_15458 13 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 153 253 (Polychromatic418967fa.accept_7_5_6_1_1_407 12 153 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 153 253 (accept_3_3 11 153 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 153 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 10 153 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 153 253
  (Polychromatic418967fa.accept_7_2_6_1_1_73 9 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 153 253 (accept_3_3 8 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  153 253 (Polychromatic418967fa.accept_14_7_13_1_1_922 7 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 153 253 (Polychromatic418967fa.accept_16_6_9_13_1_2751 6 153 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 153 253 (accept_3_3 5 153 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 153 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 153 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 153 253
  (Polychromatic418967fa.accept_12_3_9_1_1_290 3 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 153 253 (accept_3_3 2 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  153 253 (Polychromatic418967fa.accept_15_1_3_13_1_2548 1 153 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 153
  253))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  102 152 253 (Eq.refl Bool.true) (allA_of_3_1 102 152 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ' 103 151
  253 (Eq.refl Bool.true) (allA_succ_of_accept 102 151 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 102 151 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 151 253 (accept_3_3 101 151 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 151 253
  (Polychromatic418967fa.accept_15_10_1_13_1_2609 100 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 99 151 253 (Polychromatic418967fa.accept_28_15_11_1_1_15457 99 151 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 151 253 (accept_3_3 98 151 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 151 253 (Polychromatic418967fa.accept_21_13_4_1_1_942 97 151
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 151 253
  (Polychromatic418967fa.accept_7_5_4_1_1_412 96 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 151 253 (accept_3_3 95 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  94 151 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 94 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 151 253 (Polychromatic418967fa.accept_9_3_7_1_1_143 93 151 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 151 253 (accept_3_3 92 151 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 91 151 253 (Polychromatic418967fa.accept_21_7_4_1_1_3300 91 151 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 151 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 90 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 151 253 (accept_3_3 89 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  88 151 253 (Polychromatic418967fa.accept_10_8_1_3_1_1374 88 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 151 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 87 151 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 151 253 (accept_3_3 86 151 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 85 151 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 85 151 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 151 253
  (Polychromatic418967fa.accept_9_3_7_1_1_143 84 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 151 253 (accept_3_3 83 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 151 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 82 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 151 253 (Polychromatic418967fa.accept_19_5_18_6_1_7191 81 151 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 151 253 (accept_3_3 80 151 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 151 253 (Polychromatic418967fa.accept_13_1_8_6_1_1016 79 151
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 151 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 78 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 151 253 (accept_3_3 77 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 151 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 76 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 151 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 75 151 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 151 253 (accept_3_3 74 151 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 151 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 73 151 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 151 253
  (Polychromatic418967fa.accept_10_2_1_3_1_233 72 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 151 253 (accept_3_3 71 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 151 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 70 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 151 253 (Polychromatic418967fa.accept_9_6_7_1_1_145 69 151 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 151 253 (accept_3_3 68 151 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 151 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 67 151 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 151 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 66 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 151 253 (accept_3_3 65 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 151 253 (Polychromatic418967fa.accept_19_7_18_6_1_3095 64 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 151 253 (Polychromatic418967fa.accept_13_11_8_6_1_1023 63 151 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 151 253 (accept_3_3 62 151 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 151 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 61 151 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 151 253
  (Polychromatic418967fa.accept_9_6_7_1_1_145 60 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 151 253 (accept_3_3 59 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 151 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 58 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 151 253 (Polychromatic418967fa.accept_9_3_7_1_1_143 57 151 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 151 253 (accept_3_3 56 151 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 151 253 (Polychromatic418967fa.accept_15_10_1_13_1_2609 55 151 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 151 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 54 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 151 253 (accept_3_3 53 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 151 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 52 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 151 253 (Polychromatic418967fa.accept_9_6_7_1_1_145 51 151 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 151 253 (accept_3_3 50 151 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 151 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 49 151 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 151 253
  (Polychromatic418967fa.accept_9_3_7_1_1_143 48 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 151 253 (accept_3_3 47 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 151 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 46 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 151 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 45 151 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 151 253 (accept_3_3 44 151 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 151 253 (Polychromatic418967fa.accept_19_5_18_6_1_7191 43 151 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 151 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 42 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 151 253 (accept_3_3 41 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 151 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 40 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 151 253 (Polychromatic418967fa.accept_9_3_7_1_1_143 39 151 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 151 253 (accept_3_3 38 151 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 151 253 (Polychromatic418967fa.accept_13_11_8_6_1_1023 37 151 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 151 253
  (Polychromatic418967fa.accept_16_4_7_13_1_2795 36 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 151 253 (accept_3_3 35 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 151 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 151 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 33 151 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 151 253 (accept_3_3 32 151 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 151 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 31 151 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 151 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 30 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 151 253 (accept_3_3 29 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 151 253 (Polychromatic418967fa.accept_10_8_1_3_1_1374 28 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 151 253 (Polychromatic418967fa.accept_13_1_8_6_1_1016 27 151 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 151 253 (accept_3_3 26 151 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 151 253 (Polychromatic418967fa.accept_15_10_1_13_1_2609 25 151
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 151 253
  (Polychromatic418967fa.accept_7_3_4_1_1_71 24 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 151 253 (accept_3_3 23 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 151 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 151 253 (Polychromatic418967fa.accept_9_3_7_1_1_143 21 151 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 151 253 (accept_3_3 20 151 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 151 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 19 151 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 151 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 18 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 151 253 (accept_3_3 17 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 151 253 (Polychromatic418967fa.accept_18_16_7_1_1_6332 16 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 151 253 (Polychromatic418967fa.accept_9_6_7_1_1_145 15 151 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 151 253 (accept_3_3 14 151 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 151 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 13 151 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 151 253
  (Polychromatic418967fa.accept_7_5_4_1_1_412 12 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 151 253 (accept_3_3 11 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 151 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 151 253 (Polychromatic418967fa.accept_16_9_7_13_1_4997 9 151 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 151 253 (accept_3_3 8 151 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 151 253 (Polychromatic418967fa.accept_19_7_18_6_1_3095 7 151
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 151 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 6 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 151 253 (accept_3_3 5 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  151 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 4 151 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 151 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 3 151 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 151 253 (accept_3_3 2 151 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 151 253 (Polychromatic418967fa.accept_13_1_8_6_1_1016 1 151 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 151
  253))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (allB_succ'
  104 150 253 (Eq.refl Bool.true) (allA_succ_of_accept 103 150 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 103 150
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 150 253
  (Polychromatic418967fa.accept_7_4_3_1_1_87 102 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 101 150 253 (accept_3_3 101 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  100 150 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 100 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 99 150 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 99 150 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 150 253 (accept_3_3 98 150 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 97 150 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 97 150 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 150 253
  (Polychromatic418967fa.accept_7_5_3_1_1_424 96 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 150 253 (accept_3_3 95 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  94 150 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 94 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 150 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 93 150 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 150 253 (accept_3_3 92 150 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 91 150 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 91 150 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 150 253
  (Polychromatic418967fa.accept_13_12_7_6_1_1015 90 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 150 253 (accept_3_3 89 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  88 150 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 88 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 150 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 87 150 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 150 253 (accept_3_3 86 150 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 85 150 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 85 150 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 150 253
  (Polychromatic418967fa.accept_9_3_6_1_1_24 84 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 150 253 (accept_3_3 83 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 150 253 (Polychromatic418967fa.accept_7_5_3_1_1_424 82 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 150 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 81 150 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 150 253 (accept_3_3 80 150 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 79 150 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 79 150 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 150 253
  (Polychromatic418967fa.accept_21_15_3_1_1_6338 78 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 150 253 (accept_3_3 77 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 150 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 76 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 150 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 75 150 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 150 253 (accept_3_3 74 150 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 150 253 (Polychromatic418967fa.accept_16_9_6_13_1_3831 73 150 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 150 253
  (Polychromatic418967fa.accept_7_2_3_1_1_10 72 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 150 253 (accept_3_3 71 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 150 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 70 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 150 253 (Polychromatic418967fa.accept_13_4_7_6_1_2359 69 150 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 150 253 (accept_3_3 68 150 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 150 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 67 150 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 150 253
  (Polychromatic418967fa.accept_9_3_6_1_1_24 66 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 150 253 (accept_3_3 65 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 150 253 (Polychromatic418967fa.accept_13_12_7_6_1_1015 64 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 150 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 63 150 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 150 253 (accept_3_3 62 150 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 61 150 253 (Polychromatic418967fa.accept_7_5_3_1_1_424 61 150 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 150 253
  (Polychromatic418967fa.accept_7_4_3_1_1_87 60 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 150 253 (accept_3_3 59 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 150 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 58 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 150 253 (Polychromatic418967fa.accept_9_3_6_1_1_24 57 150 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 150 253 (accept_3_3 56 150 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 150 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 55 150 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 150 253
  (Polychromatic418967fa.accept_7_5_3_1_1_424 54 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 150 253 (accept_3_3 53 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 150 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 52 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 150 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 150 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 150 253 (accept_3_3 50 150 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 150 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 49 150 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 150 253
  (Polychromatic418967fa.accept_9_3_6_1_1_24 48 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 150 253 (accept_3_3 47 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 150 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 46 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 150 253 (Polychromatic418967fa.accept_18_9_6_1_1_3687 45 150 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 150 253 (accept_3_3 44 150 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 150 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 150 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 150 253
  (Polychromatic418967fa.accept_19_4_17_6_1_12656 42 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 41 150 253 (accept_3_3 41 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 40 150 253 (Polychromatic418967fa.accept_7_5_3_1_1_424 40 150 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 150 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 150 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 150 253 (accept_3_3 38 150 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 150 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 37
  150 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 150 253
  (Polychromatic418967fa.accept_16_4_6_13_1_1874 36 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 150 253 (accept_3_3 35 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 150 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 34 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 150 253 (Polychromatic418967fa.accept_7_5_3_1_1_424 33 150 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 150 253 (accept_3_3 32 150 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 150 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 150 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 150 253
  (Polychromatic418967fa.accept_7_2_3_1_1_10 30 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 150 253 (accept_3_3 29 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 150 253 (Polychromatic418967fa.accept_19_9_17_6_1_3108 28 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 150 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 150 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 150 253 (accept_3_3 26 150 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 150 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 25 150 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 150 253
  (Polychromatic418967fa.accept_27_24_15_10_1_15456 24 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 150 253 (accept_3_3 23 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 150 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 22 150 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 150 253 (Polychromatic418967fa.accept_9_3_6_1_1_24 21 150 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 150 253 (accept_3_3 20 150 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 150 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 19
  150 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 150 253
  (Polychromatic418967fa.accept_7_4_3_1_1_87 18 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 150 253 (accept_3_3 17 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 150 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 16 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 150 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 150 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 150 253 (accept_3_3 14 150 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 150 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 13 150 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 150 253
  (Polychromatic418967fa.accept_7_5_3_1_1_424 12 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 150 253 (accept_3_3 11 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 150 253 (Polychromatic418967fa.accept_21_10_3_1_1_3323 10 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 150 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 9 150 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 150 253 (accept_3_3 8 150 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 150 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 150 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 150 253
  (Polychromatic418967fa.accept_17_6_14_15_1_5505 6 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 150 253 (accept_3_3 5 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  150 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 4 150 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 150 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 150 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 150 253 (accept_3_3 2 150 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 150 253 (Polychromatic418967fa.accept_13_1_7_6_1_142 1 150 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 150
  253))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 105 149 253 (Eq.refl Bool.true) (allA_of_3_1 105 149 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 106 148 253 (Eq.refl Bool.true) (allA_succ_of_accept 105 148 253 (Polychromatic418967fa.accept_6_3_4_1_1_8
  105 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 148 253 (accept_3_3
  104 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 148 253
  (Polychromatic418967fa.accept_13_12_5_6_1_1050 103 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 148 253 (Polychromatic418967fa.accept_9_3_4_1_1_22 102 148 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 148 253 (accept_3_3 101 148 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 148 253 (Polychromatic418967fa.accept_14_2_8_1_1_1647 100 148
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 148 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 99 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 148 253 (accept_3_3 98 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 148 253 (Polychromatic418967fa.accept_8_1_4_5_1_48 97 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 148 253 (Polychromatic418967fa.accept_9_6_4_1_1_390 96 148 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 148 253 (accept_3_3 95 148 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 94 148 253 (Polychromatic418967fa.accept_12_10_4_1_1_1843 94 148 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 148 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 93 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 148 253 (accept_3_3 92 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 148 253 (Polychromatic418967fa.accept_10_1_8_3_1_947 91 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 148 253 (Polychromatic418967fa.accept_13_12_5_6_1_1050 90 148 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 148 253 (accept_3_3 89 148 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 148 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 88 148 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 148 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 87 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 148 253 (accept_3_3 86 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 148 253 (Polychromatic418967fa.accept_10_5_8_3_1_229 85 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 148 253 (Polychromatic418967fa.accept_9_3_4_1_1_22 84 148 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 148 253 (accept_3_3 83 148 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 82 148 253 (Polychromatic418967fa.accept_12_10_4_1_1_1843 82 148 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 148 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 81 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 148 253 (accept_3_3 80 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 148 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 79 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 148 253 (Polychromatic418967fa.accept_9_6_4_1_1_390 78 148 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 148 253 (accept_3_3 77 148 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 148 253 (Polychromatic418967fa.accept_10_6_8_3_1_930 76 148 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 148 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 75 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 148 253 (accept_3_3 74 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 148 253 (Polychromatic418967fa.accept_8_1_4_5_1_48 73 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 148 253 (Polychromatic418967fa.accept_14_2_8_1_1_1647 72 148 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 148 253 (accept_3_3 71 148 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 148 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 70 148 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 148 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 69 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 148 253 (accept_3_3 68 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 148 253 (Polychromatic418967fa.accept_19_10_15_6_1_5772 67 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 148 253 (Polychromatic418967fa.accept_9_3_4_1_1_22 66 148 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 148 253 (accept_3_3 65 148 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 148 253 (Polychromatic418967fa.accept_13_12_5_6_1_1050 64 148 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 148 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 63 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 148 253 (accept_3_3 62 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 148 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 61 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 148 253 (Polychromatic418967fa.accept_9_6_4_1_1_390 60 148 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 148 253 (accept_3_3 59 148 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 148 253 (Polychromatic418967fa.accept_12_10_4_1_1_1843 58 148 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 148 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 57 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 148 253 (accept_3_3 56 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 148 253 (Polychromatic418967fa.accept_10_5_8_3_1_229 55 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 148 253 (Polychromatic418967fa.accept_16_6_4_13_1_3841 54 148 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 148 253 (accept_3_3 53 148 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 148 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 52 148 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 148 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 51 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 148 253 (accept_3_3 50 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 148 253 (Polychromatic418967fa.accept_8_1_4_5_1_48 49 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 148 253 (Polychromatic418967fa.accept_9_3_4_1_1_22 48 148 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 148 253 (accept_3_3 47 148 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 148 253 (Polychromatic418967fa.accept_10_6_8_3_1_930 46 148 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 148 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 45 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 148 253 (accept_3_3 44 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 148 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 43 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 148 253 (Polychromatic418967fa.accept_9_6_4_1_1_390 42 148 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 148 253 (accept_3_3 41 148 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 148 253 (Polychromatic418967fa.accept_13_1_5_6_1_1048 40 148 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 148 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 39 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 148 253 (accept_3_3 38 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 148 253 (Polychromatic418967fa.accept_13_11_5_6_1_519 37 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 148 253 (Polychromatic418967fa.accept_10_6_8_3_1_930 36 148 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 148 253 (accept_3_3 35 148 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 148 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 34 148 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 148 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 33 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 148 253 (accept_3_3 32 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 148 253 (Polychromatic418967fa.accept_10_1_8_3_1_947 31 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 148 253 (Polychromatic418967fa.accept_9_3_4_1_1_22 30 148 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 148 253 (accept_3_3 29 148 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 148 253 (Polychromatic418967fa.accept_16_12_4_13_1_3827 28 148 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 148 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 27 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 148 253 (accept_3_3 26 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 148 253 (Polychromatic418967fa.accept_8_1_4_5_1_48 25 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 148 253 (Polychromatic418967fa.accept_9_6_4_1_1_390 24 148 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 148 253 (accept_3_3 23 148 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 148 253 (Polychromatic418967fa.accept_12_10_4_1_1_1843 22 148 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 148 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 21 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 148 253 (accept_3_3 20 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 148 253 (Polychromatic418967fa.accept_25_19_23_3_1_15455 19 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 148 253 (Polychromatic418967fa.accept_17_1_12_15_1_1263 18 148 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 148 253 (accept_3_3 17 148 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 148 253 (Polychromatic418967fa.accept_9_7_4_1_1_391
  16 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 148 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 15 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 148 253 (accept_3_3 14 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 148 253 (Polychromatic418967fa.accept_19_13_15_6_1_7131 13 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 148 253 (Polychromatic418967fa.accept_9_3_4_1_1_22 12 148 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 148 253 (accept_3_3 11 148 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 148 253 (Polychromatic418967fa.accept_12_10_4_1_1_1843 10 148 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 148 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 9 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 148 253 (accept_3_3 8 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  148 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 7 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 148 253 (Polychromatic418967fa.accept_9_6_4_1_1_390 6 148 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 148 253 (accept_3_3 5 148 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 148 253 (Polychromatic418967fa.accept_13_4_5_6_1_3201 4 148 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 148 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 3 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 148 253 (accept_3_3 2 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  148 253 (Polychromatic418967fa.accept_8_1_4_5_1_48 1 148 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 148
  253))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 107 147 253 (Eq.refl Bool.true) (allA_succ_of_accept 106 147 253 (Polychromatic418967fa.accept_4_2_3_1_1_2
  106 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 147 253
  (Polychromatic418967fa.accept_9_6_3_1_1_155 105 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 147 253 (accept_3_3 104 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  103 147 253 (Polychromatic418967fa.accept_9_4_3_1_1_154 103 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 147 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 102 147 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 147 253 (accept_3_3 101 147 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 100 147 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 100 147 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 147 253
  (Polychromatic418967fa.accept_18_9_3_1_1_2559 99 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 147 253 (accept_3_3 98 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 147 253 (Polychromatic418967fa.accept_9_7_3_1_1_386 97 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 147 253 (Polychromatic418967fa.accept_9_6_3_1_1_155 96 147 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 147 253 (accept_3_3 95 147 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 94 147 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 94 147 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 147 253
  (Polychromatic418967fa.accept_12_9_3_1_1_303 93 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 147 253 (accept_3_3 92 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 147 253 (Polychromatic418967fa.accept_15_1_12_13_1_944 91 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 147 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 90 147 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 147 253 (accept_3_3 89 147 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 88 147 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 88 147 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 147 253
  (Polychromatic418967fa.accept_9_6_3_1_1_155 87 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 147 253 (accept_3_3 86 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 147 253 (Polychromatic418967fa.accept_9_4_3_1_1_154 85 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 147 253 (Polychromatic418967fa.accept_10_4_7_3_1_54 84 147 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 147 253 (accept_3_3 83 147 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 82 147 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 82 147 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 147 253
  (Polychromatic418967fa.accept_12_9_3_1_1_303 81 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 147 253 (accept_3_3 80 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 147 253 (Polychromatic418967fa.accept_9_7_3_1_1_386 79 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 147 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 147 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 147 253 (accept_3_3 77 147 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 147 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 76 147 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 147 253
  (Polychromatic418967fa.accept_10_5_7_3_1_561 75 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 147 253 (accept_3_3 74 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 147 253 (Polychromatic418967fa.accept_17_5_11_15_1_5445 73 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 147 253 (Polychromatic418967fa.accept_13_7_4_6_1_3221 72 147 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 147 253 (accept_3_3 71 147 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 147 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 70 147 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 147 253
  (Polychromatic418967fa.accept_9_6_3_1_1_155 69 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 147 253 (accept_3_3 68 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 147 253 (Polychromatic418967fa.accept_9_4_3_1_1_154 67 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 147 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 147 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 147 253 (accept_3_3 65 147 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 147 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 64 147 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 147 253
  (Polychromatic418967fa.accept_13_11_4_6_1_1006 63 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 147 253 (accept_3_3 62 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 147 253 (Polychromatic418967fa.accept_9_7_3_1_1_386 61 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 147 253 (Polychromatic418967fa.accept_9_6_3_1_1_155 60 147 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 147 253 (accept_3_3 59 147 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 147 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 58 147 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 147 253
  (Polychromatic418967fa.accept_12_9_3_1_1_303 57 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 147 253 (accept_3_3 56 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 147 253 (Polychromatic418967fa.accept_10_5_7_3_1_561 55 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 147 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 147 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 147 253 (accept_3_3 53 147 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 147 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 52 147 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 147 253
  (Polychromatic418967fa.accept_9_6_3_1_1_155 51 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 147 253 (accept_3_3 50 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 147 253 (Polychromatic418967fa.accept_9_4_3_1_1_154 49 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 147 253 (Polychromatic418967fa.accept_13_9_4_6_1_1005 48 147 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 147 253 (accept_3_3 47 147 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 147 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 46 147 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 147 253
  (Polychromatic418967fa.accept_10_5_7_3_1_561 45 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 147 253 (accept_3_3 44 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 147 253 (Polychromatic418967fa.accept_9_7_3_1_1_386 43 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 147 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 147 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 147 253 (accept_3_3 41 147 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 147 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 147 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 147 253
  (Polychromatic418967fa.accept_17_5_11_15_1_5445 39 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 38 147 253 (accept_3_3 38 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 37 147 253 (Polychromatic418967fa.accept_13_11_4_6_1_1006 37 147 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 147 253 (Polychromatic418967fa.accept_10_6_7_3_1_547 36 147
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 147 253 (accept_3_3 35 147
  253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 147 253 (Polychromatic418967fa.accept_4_2_3_1_1_2
  34 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 147 253
  (Polychromatic418967fa.accept_9_6_3_1_1_155 33 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 147 253 (accept_3_3 32 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 147 253 (Polychromatic418967fa.accept_9_4_3_1_1_154 31 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 147 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 147 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 147 253 (accept_3_3 29 147 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 147 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 147 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 147 253
  (Polychromatic418967fa.accept_14_13_7_1_1_1618 27 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 147 253 (accept_3_3 26 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 147 253 (Polychromatic418967fa.accept_9_7_3_1_1_386 25 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 147 253 (Polychromatic418967fa.accept_9_6_3_1_1_155 24 147 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 147 253 (accept_3_3 23 147 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 147 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 147 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 147 253
  (Polychromatic418967fa.accept_12_9_3_1_1_303 21 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 147 253 (accept_3_3 20 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 147 253 (Polychromatic418967fa.accept_25_19_22_3_1_15454 19 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 18 147 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 147 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 147 253 (accept_3_3 17 147 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 147 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 147 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 147 253
  (Polychromatic418967fa.accept_9_6_3_1_1_155 15 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 147 253 (accept_3_3 14 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 147 253 (Polychromatic418967fa.accept_9_4_3_1_1_154 13 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 147 253 (Polychromatic418967fa.accept_18_12_3_1_1_3685 12 147 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 147 253 (accept_3_3 11 147 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 147 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 147 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 147 253
  (Polychromatic418967fa.accept_12_9_3_1_1_303 9 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 147 253 (accept_3_3 8 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  147 253 (Polychromatic418967fa.accept_9_7_3_1_1_386 7 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 147 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 147 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 147 253 (accept_3_3 5 147 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 147 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 147 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 147 253
  (Polychromatic418967fa.accept_15_3_12_13_1_2549 3 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 147 253 (accept_3_3 2 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  147 253 (Polychromatic418967fa.accept_15_1_12_13_1_944 1 147 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 147
  253)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 108 146 253 (Eq.refl Bool.true) (allA_of_3_1 108 146 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 109 145 253 (Eq.refl Bool.true) (allA_succ_of_accept 108 145 253
  (Polychromatic418967fa.accept_7_3_5_1_1_72 108 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 107 145 253 (accept_3_3 107 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  106 145 253 (Polychromatic418967fa.accept_15_1_10_13_1_939 106 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 105 145 253 (Polychromatic418967fa.accept_13_1_2_6_1_515 105 145 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 145 253 (accept_3_3 104 145 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 145 253
  (Polychromatic418967fa.accept_13_12_2_6_1_2396 103 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 145 253 (Polychromatic418967fa.accept_7_4_5_1_1_418 102 145 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 145 253 (accept_3_3 101 145 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 145 253 (Polychromatic418967fa.accept_8_4_1_5_1_186 100 145
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 145 253
  (Polychromatic418967fa.accept_13_8_2_6_1_2385 99 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 145 253 (accept_3_3 98 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 145 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 97 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 145 253 (Polychromatic418967fa.accept_21_12_19_1_1_2028 96 145 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 145 253 (accept_3_3 95 145 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 145 253 (Polychromatic418967fa.accept_7_3_5_1_1_72 94 145 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 145 253
  (Polychromatic418967fa.accept_15_3_10_13_1_2605 93 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 92 145 253 (accept_3_3 92 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 91 145 253 (Polychromatic418967fa.accept_15_1_10_13_1_939 91 145 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 145 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 90 145 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 145 253 (accept_3_3 89 145 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 145 253 (Polychromatic418967fa.accept_7_4_5_1_1_418
  88 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 145 253
  (Polychromatic418967fa.accept_7_3_5_1_1_72 87 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 145 253 (accept_3_3 86 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 145 253 (Polychromatic418967fa.accept_16_5_1_13_1_1053 85 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 145 253 (Polychromatic418967fa.accept_8_4_1_5_1_186 84 145 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 145 253 (accept_3_3 83 145 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 82 145 253 (Polychromatic418967fa.accept_10_2_5_3_1_1408 82 145 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 145 253
  (Polychromatic418967fa.accept_7_4_5_1_1_418 81 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 145 253 (accept_3_3 80 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 145 253 (Polychromatic418967fa.accept_13_1_2_6_1_515 79 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 145 253 (Polychromatic418967fa.accept_10_8_5_3_1_543 78 145 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 145 253 (accept_3_3 77 145 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 145 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 76 145 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 145 253
  (Polychromatic418967fa.accept_13_10_2_6_1_1044 75 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 145 253 (accept_3_3 74 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 145 253 (Polychromatic418967fa.accept_7_3_5_1_1_72 73 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 145 253 (Polychromatic418967fa.accept_10_2_5_3_1_1408 72 145 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 145 253 (accept_3_3 71 145 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 145 253 (Polychromatic418967fa.accept_19_13_12_6_1_11362 70
  145 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 145 253
  (Polychromatic418967fa.accept_7_6_5_1_1_416 69 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 145 253 (accept_3_3 68 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 145 253 (Polychromatic418967fa.accept_7_4_5_1_1_418 67 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 145 253 (Polychromatic418967fa.accept_7_3_5_1_1_72 66 145 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 145 253 (accept_3_3 65 145 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 145 253 (Polychromatic418967fa.accept_13_12_2_6_1_2396 64 145 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 145 253
  (Polychromatic418967fa.accept_15_3_10_13_1_2605 63 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 145 253 (accept_3_3 62 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 145 253 (Polychromatic418967fa.accept_13_9_2_6_1_514 61 145 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 145 253 (Polychromatic418967fa.accept_7_4_5_1_1_418 60 145 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 145 253 (accept_3_3 59 145 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 145 253 (Polychromatic418967fa.accept_10_8_5_3_1_543
  58 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 145 253
  (Polychromatic418967fa.accept_10_7_5_3_1_542 57 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 145 253 (accept_3_3 56 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 145 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 55 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 145 253 (Polychromatic418967fa.accept_19_16_12_6_1_9970 54 145 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 145 253 (accept_3_3 53 145 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 145 253 (Polychromatic418967fa.accept_7_3_5_1_1_72 52 145 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 145 253
  (Polychromatic418967fa.accept_13_12_2_6_1_2396 51 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 145 253 (accept_3_3 50 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 145 253 (Polychromatic418967fa.accept_13_10_2_6_1_1044 49 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 145 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 48 145 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 145 253 (accept_3_3 47 145 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 145 253 (Polychromatic418967fa.accept_7_4_5_1_1_418 46 145 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 145 253
  (Polychromatic418967fa.accept_7_3_5_1_1_72 45 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 145 253 (accept_3_3 44 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 145 253 (Polychromatic418967fa.accept_13_4_2_6_1_1043 43 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 145 253 (Polychromatic418967fa.accept_10_2_5_3_1_1408 42 145 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 145 253 (accept_3_3 41 145 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 145 253 (Polychromatic418967fa.accept_13_1_2_6_1_515 40 145
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 145 253
  (Polychromatic418967fa.accept_7_4_5_1_1_418 39 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 145 253 (accept_3_3 38 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 145 253 (Polychromatic418967fa.accept_10_7_5_3_1_542 37 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 145 253 (Polychromatic418967fa.accept_8_4_1_5_1_186 36 145 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 145 253 (accept_3_3 35 145 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 145 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 34 145 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 145 253
  (Polychromatic418967fa.accept_15_3_10_13_1_2605 33 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 32 145 253 (accept_3_3 32 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 31 145 253 (Polychromatic418967fa.accept_7_3_5_1_1_72 31 145 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 145 253 (Polychromatic418967fa.accept_13_4_2_6_1_1043 30 145
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 145 253 (accept_3_3 29 145
  253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 145 253
  (Polychromatic418967fa.accept_8_4_1_5_1_186 28 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 27 145 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 27 145 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 145 253 (accept_3_3 26 145 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 25 145 253 (Polychromatic418967fa.accept_7_4_5_1_1_418 25 145 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 145 253 (Polychromatic418967fa.accept_7_3_5_1_1_72 24
  145 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 145 253 (accept_3_3 23
  145 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 145 253
  (Polychromatic418967fa.accept_10_2_5_3_1_1408 22 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 21 145 253 (Polychromatic418967fa.accept_13_8_2_6_1_2385 21 145 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 145 253 (accept_3_3 20 145 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 19 145 253 (Polychromatic418967fa.accept_15_4_10_13_1_2565 19 145 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 145 253
  (Polychromatic418967fa.accept_7_4_5_1_1_418 18 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 145 253 (accept_3_3 17 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 145 253 (Polychromatic418967fa.accept_15_1_10_13_1_939 16 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 145 253 (Polychromatic418967fa.accept_19_15_12_6_1_8634 15 145 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 145 253 (accept_3_3 14 145 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 145 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 13 145 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 145 253
  (Polychromatic418967fa.accept_8_4_1_5_1_186 12 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 145 253 (accept_3_3 11 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 145 253 (Polychromatic418967fa.accept_7_3_5_1_1_72 10 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 145 253 (Polychromatic418967fa.accept_13_9_2_6_1_514 9 145 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 145 253 (accept_3_3 8 145 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 145 253 (Polychromatic418967fa.accept_10_7_5_3_1_542 7 145 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 145 253
  (Polychromatic418967fa.accept_7_6_5_1_1_416 6 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 145 253 (accept_3_3 5 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  145 253 (Polychromatic418967fa.accept_7_4_5_1_1_418 4 145 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 145 253 (Polychromatic418967fa.accept_7_3_5_1_1_72 3 145 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 145 253 (accept_3_3 2 145 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 145 253 (Polychromatic418967fa.accept_13_1_2_6_1_515 1 145 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 145
  253)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 110 144 253 (Eq.refl Bool.true) (allA_succ_of_accept 109 144 253
  (Polychromatic418967fa.accept_10_9_4_3_1_539 109 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 108 144 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 108 144 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 144 253 (accept_3_3 107 144 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 106 144 253 (Polychromatic418967fa.accept_13_2_1_6_1_2365 106 144 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 144 253
  (Polychromatic418967fa.accept_27_24_9_10_1_15453 105 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 104 144 253 (accept_3_3 104 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 103 144 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 103 144 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 144 253 (Polychromatic418967fa.accept_22_14_12_11_1_9182 102
  144 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 144 253 (accept_3_3 101
  144 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 144 253
  (Polychromatic418967fa.accept_13_9_1_6_1_510 100 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 99 144 253 (Polychromatic418967fa.accept_10_9_4_3_1_539 99 144 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 144 253 (accept_3_3 98 144 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 97 144 253 (Polychromatic418967fa.accept_10_7_4_3_1_560 97 144 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 144 253
  (Polychromatic418967fa.accept_7_5_4_1_1_412 96 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 144 253 (accept_3_3 95 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  94 144 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 94 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 144 253 (Polychromatic418967fa.accept_13_2_1_6_1_2365 93 144 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 144 253 (accept_3_3 92 144 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 144 253 (Polychromatic418967fa.accept_17_6_8_15_1_10655 91 144
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 144 253
  (Polychromatic418967fa.accept_19_14_11_6_1_7151 90 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 89 144 253 (accept_3_3 89 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 88 144 253 (Polychromatic418967fa.accept_21_4_18_1_1_6333 88 144 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 144 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 87 144 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 144 253 (accept_3_3 86 144 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 144 253 (Polychromatic418967fa.accept_13_7_1_6_1_3287
  85 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 144 253
  (Polychromatic418967fa.accept_22_18_12_11_1_5892 84 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 83 144 253 (accept_3_3 83 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 82 144 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 82 144 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 144 253 (Polychromatic418967fa.accept_13_3_1_6_1_509 81 144
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 144 253 (accept_3_3 80 144
  253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 144 253
  (Polychromatic418967fa.accept_10_9_4_3_1_539 79 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 78 144 253 (Polychromatic418967fa.accept_15_3_9_13_1_1681 78 144 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 144 253 (accept_3_3 77 144 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 76 144 253 (Polychromatic418967fa.accept_22_10_12_11_1_7412 76 144 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 144 253
  (Polychromatic418967fa.accept_7_5_4_1_1_412 75 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 144 253 (accept_3_3 74 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 144 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 73 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 144 253 (Polychromatic418967fa.accept_13_7_1_6_1_3287 72 144 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 144 253 (accept_3_3 71 144 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 144 253 (Polychromatic418967fa.accept_13_5_1_6_1_2367 70 144
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 144 253
  (Polychromatic418967fa.accept_10_9_4_3_1_539 69 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 144 253 (accept_3_3 68 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 144 253 (Polychromatic418967fa.accept_10_7_4_3_1_560 67 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 144 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 66 144 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 144 253 (accept_3_3 65 144 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 144 253 (Polychromatic418967fa.accept_15_4_9_13_1_2582 64 144 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 144 253
  (Polychromatic418967fa.accept_15_3_9_13_1_1681 63 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 144 253 (accept_3_3 62 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 144 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 61 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 144 253 (Polychromatic418967fa.accept_13_8_1_6_1_997 60 144 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 144 253 (accept_3_3 59 144 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 144 253 (Polychromatic418967fa.accept_19_1_11_6_1_7152 58 144
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 144 253
  (Polychromatic418967fa.accept_10_7_4_3_1_560 57 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 144 253 (accept_3_3 56 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 144 253 (Polychromatic418967fa.accept_13_3_1_6_1_509 55 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 144 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 54 144 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 144 253 (accept_3_3 53 144 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 144 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 52 144 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 144 253
  (Polychromatic418967fa.accept_19_13_11_6_1_3128 51 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 50 144 253 (accept_3_3 50 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 49 144 253 (Polychromatic418967fa.accept_10_9_4_3_1_539 49 144 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 144 253 (Polychromatic418967fa.accept_13_9_1_6_1_510 48 144
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 144 253 (accept_3_3 47 144
  253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 144 253
  (Polychromatic418967fa.accept_13_7_1_6_1_3287 46 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 45 144 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 45 144 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 144 253 (accept_3_3 44 144 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 43 144 253 (Polychromatic418967fa.accept_19_5_11_6_1_1909 43 144 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 144 253
  (Polychromatic418967fa.accept_13_3_1_6_1_509 42 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 144 253 (accept_3_3 41 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 144 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 40 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 144 253 (Polychromatic418967fa.accept_10_9_4_3_1_539 39 144 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 144 253 (accept_3_3 38 144 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 144 253 (Polychromatic418967fa.accept_10_7_4_3_1_560 37 144
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 144 253
  (Polychromatic418967fa.accept_19_17_11_6_1_9996 36 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 35 144 253 (accept_3_3 35 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 34 144 253 (Polychromatic418967fa.accept_13_8_1_6_1_997 34 144 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 144 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 33 144 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 144 253 (accept_3_3 32 144 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 144 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 31
  144 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 144 253
  (Polychromatic418967fa.accept_17_13_8_15_1_8135 30 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 29 144 253 (accept_3_3 29 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 28 144 253 (Polychromatic418967fa.accept_13_2_1_6_1_2365 28 144 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 144 253 (Polychromatic418967fa.accept_10_7_4_3_1_560 27 144
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 144 253 (accept_3_3 26 144
  253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 144 253
  (Polychromatic418967fa.accept_14_11_4_1_1_4255 25 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 24 144 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 24 144 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 144 253 (accept_3_3 23 144 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 22 144 253 (Polychromatic418967fa.accept_13_9_1_6_1_510 22 144 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 144 253
  (Polychromatic418967fa.accept_13_8_1_6_1_997 21 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 144 253 (accept_3_3 20 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 144 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 19 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 144 253 (Polychromatic418967fa.accept_13_5_1_6_1_2367 18 144 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 144 253 (accept_3_3 17 144 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 144 253 (Polychromatic418967fa.accept_13_3_1_6_1_509 16 144
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 144 253
  (Polychromatic418967fa.accept_13_2_1_6_1_2365 15 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 144 253 (accept_3_3 14 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 144 253 (Polychromatic418967fa.accept_17_13_8_15_1_8135 13 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 144 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 12 144 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 144 253 (accept_3_3 11 144 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 144 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 10 144 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 144 253
  (Polychromatic418967fa.accept_10_9_4_3_1_539 9 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 144 253 (accept_3_3 8 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  144 253 (Polychromatic418967fa.accept_10_7_4_3_1_560 7 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 144 253 (Polychromatic418967fa.accept_17_6_8_15_1_10655 6 144 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 144 253 (accept_3_3 5 144 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 144 253 (Polychromatic418967fa.accept_15_4_9_13_1_2582 4 144
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 144 253
  (Polychromatic418967fa.accept_7_3_4_1_1_71 3 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 144 253 (accept_3_3 2 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  144 253 (Polychromatic418967fa.accept_19_1_11_6_1_7152 1 144 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 144
  253))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 111 143 253 (Eq.refl Bool.true) (allA_of_3_1 111 143 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 112 142 253 (Eq.refl Bool.true) (allA_succ_of_accept 111 142 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 111 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 110 142 253 (accept_3_3 110 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  109 142 253 (Polychromatic418967fa.accept_13_5_12_6_1_508 109 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 108 142 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 108 142 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 142 253 (accept_3_3 107 142 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 142 253 (Polychromatic418967fa.accept_13_2_12_6_1_2394 106
  142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 142 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 105 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 142 253 (accept_3_3 104 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  103 142 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 103 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 142 253 (Polychromatic418967fa.accept_9_3_7_1_1_143 102 142 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 142 253 (accept_3_3 101 142 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 142 253 (Polychromatic418967fa.accept_12_4_10_1_1_706 100 142
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 142 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 99 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 142 253 (accept_3_3 98 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 142 253 (Polychromatic418967fa.accept_7_6_2_1_1_214 97 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 142 253 (Polychromatic418967fa.accept_9_6_7_1_1_145 96 142 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 142 253 (accept_3_3 95 142 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 94 142 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 94 142 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 142 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 93 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 142 253 (accept_3_3 92 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 142 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 91 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 142 253 (Polychromatic418967fa.accept_7_6_2_1_1_214 90 142 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 142 253 (accept_3_3 89 142 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 88 142 253 (Polychromatic418967fa.accept_12_4_10_1_1_706 88 142 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 142 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 87 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 142 253 (accept_3_3 86 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 142 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 85 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 142 253 (Polychromatic418967fa.accept_9_3_7_1_1_143 84 142 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 142 253 (accept_3_3 83 142 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 82 142 253 (Polychromatic418967fa.accept_17_14_6_15_1_3151 82 142 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 142 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 81 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 142 253 (accept_3_3 80 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 142 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 79 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 142 253 (Polychromatic418967fa.accept_9_6_7_1_1_145 78 142 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 142 253 (accept_3_3 77 142 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 142 253 (Polychromatic418967fa.accept_7_6_2_1_1_214 76 142 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 142 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 75 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 142 253 (accept_3_3 74 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 142 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 73 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 142 253 (Polychromatic418967fa.accept_13_7_12_6_1_1039 72 142 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 142 253 (accept_3_3 71 142 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 142 253 (Polychromatic418967fa.accept_13_5_12_6_1_508 70 142
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 142 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 69 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 142 253 (accept_3_3 68 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 142 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 67 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 142 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 66 142 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 142 253 (accept_3_3 65 142 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 142 253 (Polychromatic418967fa.accept_12_4_10_1_1_706 64 142 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 142 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 63 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 142 253 (accept_3_3 62 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 142 253 (Polychromatic418967fa.accept_10_1_2_3_1_1910 61 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 142 253 (Polychromatic418967fa.accept_9_6_7_1_1_145 60 142 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 142 253 (accept_3_3 59 142 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 142 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 58 142 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 142 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 57 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 142 253 (accept_3_3 56 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 142 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 55 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 142 253 (Polychromatic418967fa.accept_13_2_12_6_1_2394 54 142 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 142 253 (accept_3_3 53 142 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 142 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 52 142 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 142 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 51 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 142 253 (accept_3_3 50 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 142 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 49 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 142 253 (Polychromatic418967fa.accept_7_6_2_1_1_214 48 142 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 142 253 (accept_3_3 47 142 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 142 253 (Polychromatic418967fa.accept_13_7_12_6_1_1039 46 142 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 142 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 45 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 142 253 (accept_3_3 44 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 142 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 142 253 (Polychromatic418967fa.accept_9_6_7_1_1_145 42 142 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 142 253 (accept_3_3 41 142 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 142 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 40 142 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 142 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 39 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 142 253 (accept_3_3 38 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 142 253 (Polychromatic418967fa.accept_19_18_9_6_1_5815 37 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 142 253 (Polychromatic418967fa.accept_13_10_12_6_1_991 36 142 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 142 253 (accept_3_3 35 142 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 142 253 (Polychromatic418967fa.accept_7_6_2_1_1_214 34 142 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 142 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 33 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 142 253 (accept_3_3 32 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 142 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 142 253 (Polychromatic418967fa.accept_9_3_7_1_1_143 30 142 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 142 253 (accept_3_3 29 142 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 142 253 (Polychromatic418967fa.accept_12_4_10_1_1_706 28 142 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 142 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 27 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 142 253 (accept_3_3 26 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 142 253 (Polychromatic418967fa.accept_10_5_2_3_1_239 25 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 142 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 24 142 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 142 253 (accept_3_3 23 142 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 142 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 22 142 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 142 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 21 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 142 253 (accept_3_3 20 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 142 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 142 253 (Polychromatic418967fa.accept_13_5_12_6_1_508 18 142 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 142 253 (accept_3_3 17 142 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 142 253 (Polychromatic418967fa.accept_12_4_10_1_1_706 16 142
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 142 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 15 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 142 253 (accept_3_3 14 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 142 253 (Polychromatic418967fa.accept_7_6_2_1_1_214 13 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 142 253 (Polychromatic418967fa.accept_9_3_7_1_1_143 12 142 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 142 253 (accept_3_3 11 142 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 142 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 10 142 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 142 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 9 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 142 253 (accept_3_3 8 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  142 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 142 253 (Polychromatic418967fa.accept_7_6_2_1_1_214 6 142 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 142 253 (accept_3_3 5 142 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 142 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 4 142 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 142 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 3 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 142 253 (accept_3_3 2 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  142 253 (Polychromatic418967fa.accept_10_1_2_3_1_1910 1 142 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 142
  253))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 113 141 253 (Eq.refl Bool.true) (allA_succ_of_accept 112 141 253
  (Polychromatic418967fa.accept_6_4_3_1_1_57 112 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 111 141 253 (Polychromatic418967fa.accept_9_3_6_1_1_24 111 141 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 141 253 (accept_3_3 110 141 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 109 141 253 (Polychromatic418967fa.accept_13_5_11_6_1_505 109 141 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 141 253
  (Polychromatic418967fa.accept_10_8_1_3_1_1374 108 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 107 141 253 (accept_3_3 107 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  106 141 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 106 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 105 141 253 (Polychromatic418967fa.accept_22_17_9_11_1_7407 105 141 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 141 253 (accept_3_3 104 141 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 141 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 103 141
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 141 253
  (Polychromatic418967fa.accept_9_3_6_1_1_24 102 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 101 141 253 (accept_3_3 101 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  100 141 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 100 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 99 141 253 (Polychromatic418967fa.accept_12_3_9_1_1_290 99 141 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 141 253 (accept_3_3 98 141 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 141 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 97 141 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 141 253
  (Polychromatic418967fa.accept_13_5_11_6_1_505 96 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 141 253 (accept_3_3 95 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  94 141 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 94 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 141 253 (Polychromatic418967fa.accept_9_3_6_1_1_24 93 141 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 141 253 (accept_3_3 92 141 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 91 141 253 (Polychromatic418967fa.accept_21_7_15_1_1_6330 91 141 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 141 253
  (Polychromatic418967fa.accept_19_14_8_6_1_981 90 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 141 253 (accept_3_3 89 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  88 141 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 88 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 141 253 (Polychromatic418967fa.accept_12_3_9_1_1_290 87 141 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 141 253 (accept_3_3 86 141 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 141 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 85 141 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 141 253
  (Polychromatic418967fa.accept_9_3_6_1_1_24 84 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 141 253 (accept_3_3 83 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 141 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 82 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 141 253 (Polychromatic418967fa.accept_17_13_5_15_1_8103 81 141 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 141 253 (accept_3_3 80 141 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 141 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 79 141 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 141 253
  (Polychromatic418967fa.accept_10_8_1_3_1_1374 78 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 141 253 (accept_3_3 77 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 141 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 76 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 141 253 (Polychromatic418967fa.accept_9_3_6_1_1_24 75 141 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 141 253 (accept_3_3 74 141 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 141 253 (Polychromatic418967fa.accept_13_8_11_6_1_1035 73 141 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 141 253
  (Polychromatic418967fa.accept_10_2_1_3_1_233 72 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 141 253 (accept_3_3 71 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 141 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 70 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 141 253 (Polychromatic418967fa.accept_13_4_11_6_1_1033 69 141 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 141 253 (accept_3_3 68 141 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 141 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 67 141 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 141 253
  (Polychromatic418967fa.accept_9_3_6_1_1_24 66 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 141 253 (accept_3_3 65 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 141 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 64 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 141 253 (Polychromatic418967fa.accept_12_3_9_1_1_290 63 141 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 141 253 (accept_3_3 62 141 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 141 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 61 141 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 141 253
  (Polychromatic418967fa.accept_13_8_11_6_1_1035 60 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 141 253 (accept_3_3 59 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 141 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 58 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 141 253 (Polychromatic418967fa.accept_9_3_6_1_1_24 57 141 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 141 253 (accept_3_3 56 141 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 141 253 (Polychromatic418967fa.accept_19_17_8_6_1_7146 55 141 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 141 253
  (Polychromatic418967fa.accept_19_16_8_6_1_4407 54 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 141 253 (accept_3_3 53 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 141 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 52 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 141 253 (Polychromatic418967fa.accept_12_3_9_1_1_290 51 141 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 141 253 (accept_3_3 50 141 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 141 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 49 141 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 141 253
  (Polychromatic418967fa.accept_9_3_6_1_1_24 48 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 141 253 (accept_3_3 47 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 141 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 46 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 141 253 (Polychromatic418967fa.accept_17_11_5_15_1_8144 45 141 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 141 253 (accept_3_3 44 141 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 141 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 43 141 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 141 253
  (Polychromatic418967fa.accept_10_2_1_3_1_233 42 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 141 253 (accept_3_3 41 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 141 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 141 253 (Polychromatic418967fa.accept_9_3_6_1_1_24 39 141 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 141 253 (accept_3_3 38 141 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 141 253 (Polychromatic418967fa.accept_15_7_6_13_1_936 37 141 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 141 253
  (Polychromatic418967fa.accept_19_17_8_6_1_7146 36 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 141 253 (accept_3_3 35 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 141 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 34 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 141 253 (Polychromatic418967fa.accept_19_14_8_6_1_981 33 141 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 141 253 (accept_3_3 32 141 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 141 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 31 141 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 141 253
  (Polychromatic418967fa.accept_9_3_6_1_1_24 30 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 141 253 (accept_3_3 29 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 141 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 141 253 (Polychromatic418967fa.accept_12_3_9_1_1_290 27 141 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 141 253 (accept_3_3 26 141 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 141 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 25 141 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 141 253
  (Polychromatic418967fa.accept_17_7_5_15_1_3184 24 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 141 253 (accept_3_3 23 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 141 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 22 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 141 253 (Polychromatic418967fa.accept_9_3_6_1_1_24 21 141 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 141 253 (accept_3_3 20 141 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 141 253 (Polychromatic418967fa.accept_15_4_6_13_1_956 19 141 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 141 253
  (Polychromatic418967fa.accept_10_8_1_3_1_1374 18 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 141 253 (accept_3_3 17 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 141 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 141 253 (Polychromatic418967fa.accept_12_3_9_1_1_290 15 141 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 141 253 (accept_3_3 14 141 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 141 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 13 141 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 141 253
  (Polychromatic418967fa.accept_9_3_6_1_1_24 12 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 141 253 (accept_3_3 11 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 141 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 10 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 141 253 (Polychromatic418967fa.accept_25_9_16_3_1_15452 9 141 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 141 253 (accept_3_3 8 141 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 141 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 7 141 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 141 253
  (Polychromatic418967fa.accept_21_6_15_1_1_2050 6 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 141 253 (accept_3_3 5 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  141 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 141 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 141 253 (Polychromatic418967fa.accept_9_3_6_1_1_24 3 141 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 141 253 (accept_3_3 2 141 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 141 253 (Polychromatic418967fa.accept_24_1_21_13_1_15451 1 141 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 141
  253)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 114 140 253 (Eq.refl Bool.true) (allA_of_3_1 114 140 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 115 139 253 (Eq.refl Bool.true) (allA_succ_of_accept 114 139 253 (Polychromatic418967fa.accept_4_2_3_1_1_2
  114 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 139 253 (accept_3_3
  113 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 139 253
  (Polychromatic418967fa.accept_20_12_19_13_1_6776 112 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 111 139 253 (Polychromatic418967fa.accept_9_3_4_1_1_22 111 139 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 139 253 (accept_3_3 110 139 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 139 253 (Polychromatic418967fa.accept_20_9_19_13_1_8338 109
  139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 139 253
  (Polychromatic418967fa.accept_13_4_9_6_1_2376 108 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 107 139 253 (accept_3_3 107 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  106 139 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 106 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 105 139 253 (Polychromatic418967fa.accept_9_6_4_1_1_390 105 139 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 139 253 (accept_3_3 104 139 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 139 253 (Polychromatic418967fa.accept_7_5_6_1_1_407 103 139
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 139 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 102 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 101 139 253 (accept_3_3 101 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  100 139 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 100 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 99 139 253 (Polychromatic418967fa.accept_15_9_4_13_1_4482 99 139 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 139 253 (accept_3_3 98 139 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 139 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 97 139 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 139 253
  (Polychromatic418967fa.accept_7_5_6_1_1_407 96 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 139 253 (accept_3_3 95 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  94 139 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 94 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 139 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 93 139 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 139 253 (accept_3_3 92 139 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 91 139 253 (Polychromatic418967fa.accept_14_7_13_1_1_922 91 139 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 139 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 90 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 139 253 (accept_3_3 89 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  88 139 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 88 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 139 253 (Polychromatic418967fa.accept_9_6_4_1_1_390 87 139 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 139 253 (accept_3_3 86 139 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 85 139 253 (Polychromatic418967fa.accept_13_7_9_6_1_148 85 139 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 139 253
  (Polychromatic418967fa.accept_9_3_4_1_1_22 84 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 139 253 (accept_3_3 83 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 139 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 82 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 139 253 (Polychromatic418967fa.accept_13_3_9_6_1_502 81 139 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 139 253 (accept_3_3 80 139 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 139 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 79 139 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 139 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 78 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 139 253 (accept_3_3 77 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 139 253 (Polychromatic418967fa.accept_10_6_9_3_1_935 76 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 139 253 (Polychromatic418967fa.accept_7_5_6_1_1_407 75 139 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 139 253 (accept_3_3 74 139 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 139 253 (Polychromatic418967fa.accept_21_10_13_1_1_11019 73 139 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 139 253
  (Polychromatic418967fa.accept_7_2_6_1_1_73 72 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 139 253 (accept_3_3 71 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 139 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 70 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 139 253 (Polychromatic418967fa.accept_9_6_4_1_1_390 69 139 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 139 253 (accept_3_3 68 139 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 139 253 (Polychromatic418967fa.accept_13_2_9_6_1_501 67 139 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 139 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 66 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 139 253 (accept_3_3 65 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 139 253 (Polychromatic418967fa.accept_10_4_9_3_1_1907 64 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 139 253 (Polychromatic418967fa.accept_14_7_13_1_1_922 63 139 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 139 253 (accept_3_3 62 139 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 139 253 (Polychromatic418967fa.accept_7_5_6_1_1_407 61 139 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 139 253
  (Polychromatic418967fa.accept_9_6_4_1_1_390 60 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 139 253 (accept_3_3 59 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 139 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 58 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 139 253 (Polychromatic418967fa.accept_9_3_4_1_1_22 57 139 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 139 253 (accept_3_3 56 139 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 139 253 (Polychromatic418967fa.accept_13_3_9_6_1_502 55 139 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 139 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 54 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 139 253 (accept_3_3 53 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 139 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 52 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 139 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 51 139 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 139 253 (accept_3_3 50 139 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 139 253 (Polychromatic418967fa.accept_13_10_9_6_1_1026 49 139 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 139 253
  (Polychromatic418967fa.accept_9_3_4_1_1_22 48 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 139 253 (accept_3_3 47 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 139 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 46 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 139 253 (Polychromatic418967fa.accept_20_5_19_13_1_6717 45 139 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 139 253 (accept_3_3 44 139 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 43 139 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 43 139 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 139 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 42 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 139 253 (accept_3_3 41 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 139 253 (Polychromatic418967fa.accept_7_5_6_1_1_407 40 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 139 253 (Polychromatic418967fa.accept_9_3_4_1_1_22 39 139 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 139 253 (accept_3_3 38 139 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 139 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 37 139 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 139 253
  (Polychromatic418967fa.accept_10_6_9_3_1_935 36 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 139 253 (accept_3_3 35 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 139 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 139 253 (Polychromatic418967fa.accept_7_5_6_1_1_407 33 139 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 139 253 (accept_3_3 32 139 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 139 253 (Polychromatic418967fa.accept_17_14_3_15_1_5449 31 139 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 139 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 30 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 139 253 (accept_3_3 29 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 139 253 (Polychromatic418967fa.accept_13_2_9_6_1_501 28 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 139 253 (Polychromatic418967fa.accept_13_1_9_6_1_146 27 139 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 139 253 (accept_3_3 26 139 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 25 139 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 25 139 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 139 253
  (Polychromatic418967fa.accept_9_6_4_1_1_390 24 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 139 253 (accept_3_3 23 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 139 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 139 253 (Polychromatic418967fa.accept_9_3_4_1_1_22 21 139 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 139 253 (accept_3_3 20 139 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 139 253 (Polychromatic418967fa.accept_7_5_6_1_1_407 19 139 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 139 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 18 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 139 253 (accept_3_3 17 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 139 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 16 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 139 253 (Polychromatic418967fa.accept_9_6_4_1_1_390 15 139 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 139 253 (accept_3_3 14 139 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 13 139 253 (Polychromatic418967fa.accept_25_13_14_3_1_13640 13 139 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 139 253
  (Polychromatic418967fa.accept_7_5_6_1_1_407 12 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 139 253 (accept_3_3 11 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 139 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 139 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 9 139 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 139 253 (accept_3_3 8 139 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 139 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 7 139 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 139 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 6 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 139 253 (accept_3_3 5 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  139 253 (Polychromatic418967fa.accept_10_4_9_3_1_1907 4 139 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 139 253 (Polychromatic418967fa.accept_9_3_4_1_1_22 3 139 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 139 253 (accept_3_3 2 139 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 139 253 (Polychromatic418967fa.accept_13_1_9_6_1_146 1 139 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 139
  253)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 116 138 253 (Eq.refl Bool.true) (allA_succ_of_gcd 115 138 253 23 5 6 11 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 114 138 253
  (Polychromatic418967fa.accept_9_6_3_1_1_155 114 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 113 138 253 (accept_3_3 113 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  112 138 253 (Polychromatic418967fa.accept_9_4_3_1_1_154 112 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 111 138 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 111 138 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 138 253 (accept_3_3 110 138 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 138 253 (Polychromatic418967fa.accept_7_4_5_1_1_418 109 138
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 138 253
  (Polychromatic418967fa.accept_7_3_5_1_1_72 108 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 107 138 253 (accept_3_3 107 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  106 138 253 (Polychromatic418967fa.accept_9_7_3_1_1_386 106 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 105 138 253 (Polychromatic418967fa.accept_9_6_3_1_1_155 105 138 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 138 253 (accept_3_3 104 138 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 138 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 103 138
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 138 253
  (Polychromatic418967fa.accept_7_4_5_1_1_418 102 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 101 138 253 (accept_3_3 101 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  100 138 253 (Polychromatic418967fa.accept_15_10_3_13_1_4480 100 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 99 138 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 99 138 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 138 253 (accept_3_3 98 138 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 138 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 97 138 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 138 253
  (Polychromatic418967fa.accept_9_6_3_1_1_155 96 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 138 253 (accept_3_3 95 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  94 138 253 (Polychromatic418967fa.accept_7_3_5_1_1_72 94 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 138 253 (Polychromatic418967fa.accept_13_2_8_6_1_2390 93 138 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 92 138 253 23 4 6 11 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 91 138 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 91 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 90 138 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 90 138 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 138 253 (accept_3_3 89 138 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 88 138 253 (Polychromatic418967fa.accept_7_4_5_1_1_418 88 138 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 138 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 87
  138 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 138 253 (accept_3_3 86
  138 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 138 253
  (Polychromatic418967fa.accept_9_4_3_1_1_154 85 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 84 138 253 (Polychromatic418967fa.accept_15_9_3_13_1_1686 84 138 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 138 253 (accept_3_3 83 138 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 82 138 253 (Polychromatic418967fa.accept_20_2_18_13_1_3843 82 138 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 138 253
  (Polychromatic418967fa.accept_7_4_5_1_1_418 81 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 138 253 (accept_3_3 80 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 138 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 79 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 138 253 (Polychromatic418967fa.accept_9_6_3_1_1_155 78 138 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 138 253 (accept_3_3 77 138 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 138 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 76 138 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 138 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 75 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 138 253 (accept_3_3 74 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 138 253 (Polychromatic418967fa.accept_7_3_5_1_1_72 73 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 138 253 (Polychromatic418967fa.accept_15_12_3_13_1_4481 72 138 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 138 253 (accept_3_3 71 138 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 138 253 (Polychromatic418967fa.accept_9_7_3_1_1_386 70 138 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 69 138 253 23 3 6 11 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 68 138 253 (accept_3_3 68
  138 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 138 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 67 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 66 138 253 (Polychromatic418967fa.accept_7_3_5_1_1_72 66 138 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 138 253 (accept_3_3 65 138 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 64 138 253 (Polychromatic418967fa.accept_17_13_2_15_1_2151 64 138 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 138 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 63 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 138 253 (accept_3_3 62 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 138 253 (Polychromatic418967fa.accept_9_7_3_1_1_386 61 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 138 253 (Polychromatic418967fa.accept_7_4_5_1_1_418 60 138 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 138 253 (accept_3_3 59 138 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 138 253 (Polychromatic418967fa.accept_9_4_3_1_1_154 58 138 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 138 253
  (Polychromatic418967fa.accept_15_12_3_13_1_4481 57 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 56 138 253 (accept_3_3 56 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 55 138 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 55 138 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 138 253 (Polychromatic418967fa.accept_13_2_8_6_1_2390 54 138
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 138 253 (accept_3_3 53 138
  253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 138 253
  (Polychromatic418967fa.accept_7_3_5_1_1_72 52 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 51 138 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 51 138 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 138 253 (accept_3_3 50 138 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 49 138 253 (Polychromatic418967fa.accept_9_4_3_1_1_154 49 138 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 138 253 (Polychromatic418967fa.accept_7_6_5_1_1_416
  48 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 138 253 (accept_3_3 47
  138 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 46 138 253 23 2 6 11 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 45 138 253
  (Polychromatic418967fa.accept_7_3_5_1_1_72 45 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 138 253 (accept_3_3 44 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 138 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 138 253 (Polychromatic418967fa.accept_9_6_3_1_1_155 42 138 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 138 253 (accept_3_3 41 138 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 138 253 (Polychromatic418967fa.accept_9_4_3_1_1_154 40 138 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 138 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 39 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 138 253 (accept_3_3 38 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 138 253 (Polychromatic418967fa.accept_13_11_8_6_1_1023 37 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 138 253 (Polychromatic418967fa.accept_10_6_8_3_1_930 36 138 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 138 253 (accept_3_3 35 138 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 138 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 34 138 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 138 253
  (Polychromatic418967fa.accept_9_6_3_1_1_155 33 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 138 253 (accept_3_3 32 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 138 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 138 253 (Polychromatic418967fa.accept_16_14_10_13_1_2768 30 138 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 138 253 (accept_3_3 29 138 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 28 138 253 (Polychromatic418967fa.accept_13_2_8_6_1_2390 28 138
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 138 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 27 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 138 253 (accept_3_3 26 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 138 253 (Polychromatic418967fa.accept_7_4_5_1_1_418 25 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 138 253 (Polychromatic418967fa.accept_7_3_5_1_1_72 24 138 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 23 138 253 23 1 6 11 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 22 138 253
  (Polychromatic418967fa.accept_9_4_3_1_1_154 22 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 21 138 253 (Polychromatic418967fa.accept_10_1_8_3_1_947 21 138 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 138 253 (accept_3_3 20 138 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 19 138 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 138 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 138 253 (Polychromatic418967fa.accept_7_4_5_1_1_418
  18 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 138 253 (accept_3_3 17
  138 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 138 253
  (Polychromatic418967fa.accept_9_7_3_1_1_386 16 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 15 138 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 15 138 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 138 253 (accept_3_3 14 138 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 13 138 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 13 138 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 138 253
  (Polychromatic418967fa.accept_15_12_3_13_1_4481 12 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 11 138 253 (accept_3_3 11 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 10 138 253 (Polychromatic418967fa.accept_7_3_5_1_1_72 10 138 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 138 253 (Polychromatic418967fa.accept_15_9_3_13_1_1686 9 138
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 138 253 (accept_3_3 8 138 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7 138 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 7
  138 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 138 253
  (Polychromatic418967fa.accept_7_6_5_1_1_416 6 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 138 253 (accept_3_3 5 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  138 253 (Polychromatic418967fa.accept_7_4_5_1_1_418 4 138 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 138 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 138 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 138 253 (accept_3_3 2 138 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 138 253 (Polychromatic418967fa.accept_10_1_8_3_1_947 1 138 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 138
  253))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 117 137 253 (Eq.refl Bool.true) (allA_of_3_1 117 137 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 118 136 253 (Eq.refl Bool.true) (allA_succ_of_accept 117 136 253 (Polychromatic418967fa.accept_6_3_4_1_1_8
  117 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 136 253 (accept_3_3
  116 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 136 253
  (Polychromatic418967fa.accept_15_10_1_13_1_2609 115 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 114 136 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 114 136 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 136 253 (accept_3_3 113 136 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 136 253 (Polychromatic418967fa.accept_19_17_3_6_1_8662 112
  136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 136 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 111 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 110 136 253 (accept_3_3 110 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  109 136 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 109 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 108 136 253 (Polychromatic418967fa.accept_10_8_6_3_1_1394 108 136 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 136 253 (accept_3_3 107 136 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 136 253 (Polychromatic418967fa.accept_12_10_4_1_1_1843 106
  136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 136 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 105 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 136 253 (accept_3_3 104 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  103 136 253 (Polychromatic418967fa.accept_7_5_3_1_1_424 103 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 136 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 102 136 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 136 253 (accept_3_3 101 136 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 136 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 100 136
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 136 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 99 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 136 253 (accept_3_3 98 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 136 253 (Polychromatic418967fa.accept_10_7_6_3_1_927 97 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 136 253 (Polychromatic418967fa.accept_7_5_3_1_1_424 96 136 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 136 253 (accept_3_3 95 136 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 94 136 253 (Polychromatic418967fa.accept_12_10_4_1_1_1843 94 136 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 136 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 93 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 136 253 (accept_3_3 92 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 136 253 (Polychromatic418967fa.accept_16_11_8_13_1_3844 91 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 136 253 (Polychromatic418967fa.accept_25_15_11_3_1_15450 90 136 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 136 253 (accept_3_3 89 136 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 136 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 88 136 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 136 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 87 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 136 253 (accept_3_3 86 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 136 253 (Polychromatic418967fa.accept_15_10_1_13_1_2609 85 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 136 253 (Polychromatic418967fa.accept_16_4_8_13_1_1059 84 136 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 136 253 (accept_3_3 83 136 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 136 253 (Polychromatic418967fa.accept_7_5_3_1_1_424 82 136 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 136 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 81 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 136 253 (accept_3_3 80 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 136 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 79 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 136 253 (Polychromatic418967fa.accept_10_8_6_3_1_1394 78 136 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 136 253 (accept_3_3 77 136 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 136 253 (Polychromatic418967fa.accept_16_12_8_13_1_6073 76 136
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 136 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 75 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 136 253 (accept_3_3 74 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 136 253 (Polychromatic418967fa.accept_19_16_3_6_1_1941 73 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 136 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 72 136 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 136 253 (accept_3_3 71 136 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 70 136 253 (Polychromatic418967fa.accept_12_10_4_1_1_1843 70 136 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 136 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 69 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 136 253 (accept_3_3 68 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 136 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 67 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 136 253 (Polychromatic418967fa.accept_19_9_3_6_1_11390 66 136 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 136 253 (accept_3_3 65 136 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 136 253 (Polychromatic418967fa.accept_19_7_3_6_1_8663 64 136
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 136 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 63 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 136 253 (accept_3_3 62 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 136 253 (Polychromatic418967fa.accept_7_5_3_1_1_424 61 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 136 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 60 136 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 136 253 (accept_3_3 59 136 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 136 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 58 136 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 136 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 57 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 136 253 (accept_3_3 56 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 136 253 (Polychromatic418967fa.accept_15_10_1_13_1_2609 55 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 136 253 (Polychromatic418967fa.accept_7_5_3_1_1_424 54 136 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 136 253 (accept_3_3 53 136 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 136 253 (Polychromatic418967fa.accept_16_4_8_13_1_1059 52 136 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 136 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 51 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 136 253 (accept_3_3 50 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 136 253 (Polychromatic418967fa.accept_10_9_6_3_1_545 49 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 136 253 (Polychromatic418967fa.accept_10_8_6_3_1_1394 48 136 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 136 253 (accept_3_3 47 136 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 136 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 46 136 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 136 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 45 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 136 253 (accept_3_3 44 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 136 253 (Polychromatic418967fa.accept_16_11_8_13_1_3844 43 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 136 253 (Polychromatic418967fa.accept_15_12_1_13_1_3444 42 136 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 136 253 (accept_3_3 41 136 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 136 253 (Polychromatic418967fa.accept_7_5_3_1_1_424 40 136 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 136 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 39 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 136 253 (accept_3_3 38 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 136 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 37 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 136 253 (Polychromatic418967fa.accept_16_4_8_13_1_1059 36 136 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 136 253 (accept_3_3 35 136 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 136 253 (Polychromatic418967fa.accept_12_10_4_1_1_1843 34 136
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 136 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 33 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 136 253 (accept_3_3 32 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 136 253 (Polychromatic418967fa.accept_18_13_10_1_1_9025 31 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 136 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 30 136 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 136 253 (accept_3_3 29 136 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 136 253 (Polychromatic418967fa.accept_10_8_6_3_1_1394 28 136 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 136 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 27 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 136 253 (accept_3_3 26 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 136 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 25 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 136 253 (Polychromatic418967fa.accept_19_5_3_6_1_8642 24 136 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 136 253 (accept_3_3 23 136 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 136 253 (Polychromatic418967fa.accept_12_10_4_1_1_1843 22 136
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 136 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 21 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 136 253 (accept_3_3 20 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 136 253 (Polychromatic418967fa.accept_7_5_3_1_1_424 19 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 136 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 18 136 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 136 253 (accept_3_3 17 136 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 136 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 16 136 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 136 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 15 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 136 253 (accept_3_3 14 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 136 253 (Polychromatic418967fa.accept_18_13_10_1_1_9025 13 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 136 253 (Polychromatic418967fa.accept_7_5_3_1_1_424 12 136 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 136 253 (accept_3_3 11 136 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 136 253 (Polychromatic418967fa.accept_12_10_4_1_1_1843 10 136 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 136 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 9 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 136 253 (accept_3_3 8 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  136 253 (Polychromatic418967fa.accept_10_7_6_3_1_927 7 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 136 253 (Polychromatic418967fa.accept_22_6_4_11_1_7374 6 136 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 136 253 (accept_3_3 5 136 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 136 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 4 136 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 136 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 3 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 136 253 (accept_3_3 2 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  136 253 (Polychromatic418967fa.accept_19_1_3_6_1_5827 1 136 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 136
  253))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 119 135 253 (Eq.refl Bool.true) (allA_succ_of_accept 118 135 253 (Polychromatic418967fa.accept_4_2_3_1_1_2
  118 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 117 135 253
  (Polychromatic418967fa.accept_10_7_5_3_1_542 117 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 116 135 253 (accept_3_3 116 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  115 135 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 115 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 114 135 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 114 135 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 135 253 (accept_3_3 113 135 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 112 135 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 112 135 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 135 253
  (Polychromatic418967fa.accept_7_6_2_1_1_214 111 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 110 135 253 (accept_3_3 110 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  109 135 253 (Polychromatic418967fa.accept_22_21_3_11_1_9130 109 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 108 135 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 108 135 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 135 253 (accept_3_3 107 135 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 135 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 106 135 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 135 253
  (Polychromatic418967fa.accept_12_9_3_1_1_303 105 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 135 253 (accept_3_3 104 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  103 135 253 (Polychromatic418967fa.accept_13_12_5_6_1_1050 103 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 102 135 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 102 135 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 135 253 (accept_3_3 101 135 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 135 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 100 135
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 135 253
  (Polychromatic418967fa.accept_17_14_16_15_1_5509 99 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 98 135 253 (accept_3_3 98 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 97 135 253 (Polychromatic418967fa.accept_7_6_2_1_1_214 97 135 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 135 253 (Polychromatic418967fa.accept_17_11_16_15_1_5467 96
  135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 135 253 (accept_3_3 95
  135 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 135 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 94 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 93 135 253 (Polychromatic418967fa.accept_12_9_3_1_1_303 93 135 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 135 253 (accept_3_3 92 135 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 91 135 253 (Polychromatic418967fa.accept_19_15_2_6_1_7179 91 135 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 135 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 90 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 135 253 (accept_3_3 89 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  88 135 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 88 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 135 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 87 135 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 135 253 (accept_3_3 86 135 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 85 135 253 (Polychromatic418967fa.accept_20_5_15_13_1_5235 85 135 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 135 253
  (Polychromatic418967fa.accept_16_4_7_13_1_2795 84 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 135 253 (accept_3_3 83 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 135 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 82 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 135 253 (Polychromatic418967fa.accept_12_9_3_1_1_303 81 135 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 135 253 (accept_3_3 80 135 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 135 253 (Polychromatic418967fa.accept_13_1_5_6_1_1048 79 135
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 135 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 78 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 135 253 (accept_3_3 77 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 135 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 76 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 135 253 (Polychromatic418967fa.accept_13_10_5_6_1_1671 75 135 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 135 253 (accept_3_3 74 135 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 73 135 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 73 135 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 135 253
  (Polychromatic418967fa.accept_10_2_5_3_1_1408 72 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 71 135 253 (accept_3_3 71 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  70 135 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 70 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 69 135 253 (Polychromatic418967fa.accept_7_6_2_1_1_214 69 135 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 135 253 (accept_3_3 68 135 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 67 135 253 (Polychromatic418967fa.accept_10_7_5_3_1_542 67 135 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 135 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 66 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 135 253 (accept_3_3 65 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 135 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 64 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 135 253 (Polychromatic418967fa.accept_13_11_5_6_1_519 63 135 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 135 253 (accept_3_3 62 135 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 135 253 (Polychromatic418967fa.accept_19_4_2_6_1_7181 61 135
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 135 253
  (Polychromatic418967fa.accept_18_6_9_1_1_3769 60 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 135 253 (accept_3_3 59 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 135 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 58 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 135 253 (Polychromatic418967fa.accept_10_7_5_3_1_542 57 135 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 135 253 (accept_3_3 56 135 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 55 135 253 (Polychromatic418967fa.accept_7_6_2_1_1_214 55 135 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 135 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 54 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 135 253 (accept_3_3 53 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 135 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 52 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 135 253 (Polychromatic418967fa.accept_13_12_5_6_1_1050 51 135 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 135 253 (accept_3_3 50 135 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 135 253 (Polychromatic418967fa.accept_13_10_5_6_1_1671 49 135
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 135 253
  (Polychromatic418967fa.accept_7_6_2_1_1_214 48 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 135 253 (accept_3_3 47 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 135 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 46 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 135 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 45 135 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 135 253 (accept_3_3 44 135 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 135 253 (Polychromatic418967fa.accept_13_4_5_6_1_3201 43 135 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 135 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 42 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 135 253 (accept_3_3 41 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 135 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 135 253 (Polychromatic418967fa.accept_18_3_9_1_1_3690 39 135 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 135 253 (accept_3_3 38 135 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 37 135 253 (Polychromatic418967fa.accept_10_7_5_3_1_542 37 135
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 135 253
  (Polychromatic418967fa.accept_13_10_5_6_1_1671 36 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 135 253 (accept_3_3 35 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 135 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 135 253 (Polychromatic418967fa.accept_12_9_3_1_1_303 33 135 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 135 253 (accept_3_3 32 135 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 135 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 31 135 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 135 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 30 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 135 253 (accept_3_3 29 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 135 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 135 253 (Polychromatic418967fa.accept_7_6_2_1_1_214 27 135 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 135 253 (accept_3_3 26 135 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 135 253 (Polychromatic418967fa.accept_13_12_5_6_1_1050 25 135 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 135 253
  (Polychromatic418967fa.accept_7_3_2_1_1_225 24 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 135 253 (accept_3_3 23 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 135 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 22 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 135 253 (Polychromatic418967fa.accept_12_9_3_1_1_303 21 135 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 135 253 (accept_3_3 20 135 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 135 253 (Polychromatic418967fa.accept_22_19_3_11_1_10752 19
  135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 135 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 18 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 135 253 (accept_3_3 17 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 135 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 15 135 253 (Polychromatic418967fa.accept_19_15_2_6_1_7179 15 135 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 135 253 (accept_3_3 14 135 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 135 253 (Polychromatic418967fa.accept_7_6_2_1_1_214 13 135 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 135 253
  (Polychromatic418967fa.accept_10_2_5_3_1_1408 12 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 135 253 (accept_3_3 11 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 135 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 135 253 (Polychromatic418967fa.accept_12_9_3_1_1_303 9 135 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 135 253 (accept_3_3 8 135 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 135 253 (Polychromatic418967fa.accept_10_7_5_3_1_542 7 135 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 135 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 6 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 135 253 (accept_3_3 5 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  135 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 135 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 135 253 (Polychromatic418967fa.accept_7_3_2_1_1_225 3 135 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 135 253 (accept_3_3 2 135 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 135 253 (Polychromatic418967fa.accept_13_1_5_6_1_1048 1 135 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 135
  253)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 120 134 253 (Eq.refl Bool.true) (allA_of_3_1 120 134 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 121 133 253 (Eq.refl Bool.true) (allA_succ_of_accept 120 133 253
  (Polychromatic418967fa.accept_9_3_7_1_1_143 120 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 119 133 253 (accept_3_3 119 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  118 133 253 (Polychromatic418967fa.accept_13_1_3_6_1_158 118 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 117 133 253 (Polychromatic418967fa.accept_21_12_7_1_1_9465 117 133 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 133 253 (accept_3_3 116 133 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 133 253 (Polychromatic418967fa.accept_21_10_7_1_1_9464 115
  133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 133 253
  (Polychromatic418967fa.accept_9_6_7_1_1_145 114 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 113 133 253 (accept_3_3 113 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  112 133 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 112 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 111 133 253 (Polychromatic418967fa.accept_9_3_7_1_1_143 111 133 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 133 253 (accept_3_3 110 133 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 133 253 (Polychromatic418967fa.accept_13_5_3_6_1_3278 109 133
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 133 253
  (Polychromatic418967fa.accept_17_6_14_15_1_5505 108 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 107 133 253 (accept_3_3 107 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 106 133 253 (Polychromatic418967fa.accept_14_8_7_1_1_1615 106 133 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 133 253 (Polychromatic418967fa.accept_9_6_7_1_1_145
  105 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 133 253 (accept_3_3
  104 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 133 253
  (Polychromatic418967fa.accept_9_4_7_1_1_379 103 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 102 133 253 (Polychromatic418967fa.accept_9_3_7_1_1_143 102 133 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 133 253 (accept_3_3 101 133 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 100 133 253 (Polychromatic418967fa.accept_13_9_3_6_1_1661 100 133 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 133 253
  (Polychromatic418967fa.accept_21_15_7_1_1_6326 99 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 133 253 (accept_3_3 98 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 133 253 (Polychromatic418967fa.accept_14_13_7_1_1_1618 97 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 133 253 (Polychromatic418967fa.accept_9_6_7_1_1_145 96 133 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 133 253 (accept_3_3 95 133 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 94 133 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 94 133 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 133 253
  (Polychromatic418967fa.accept_9_3_7_1_1_143 93 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 133 253 (accept_3_3 92 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 133 253 (Polychromatic418967fa.accept_17_6_14_15_1_5505 91 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 133 253 (Polychromatic418967fa.accept_14_6_7_1_1_78 90 133 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 133 253 (accept_3_3 89 133 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 88 133 253 (Polychromatic418967fa.accept_13_10_3_6_1_1003 88 133 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 133 253
  (Polychromatic418967fa.accept_9_6_7_1_1_145 87 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 133 253 (accept_3_3 86 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 133 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 85 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 133 253 (Polychromatic418967fa.accept_9_3_7_1_1_143 84 133 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 133 253 (accept_3_3 83 133 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 82 133 253 (Polychromatic418967fa.accept_16_2_5_13_1_3842 82 133 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 133 253
  (Polychromatic418967fa.accept_16_1_5_13_1_1025 81 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 133 253 (accept_3_3 80 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 133 253 (Polychromatic418967fa.accept_13_1_3_6_1_158 79 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 133 253 (Polychromatic418967fa.accept_9_6_7_1_1_145 78 133 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 133 253 (accept_3_3 77 133 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 133 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 76 133 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 133 253
  (Polychromatic418967fa.accept_9_3_7_1_1_143 75 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 133 253 (accept_3_3 74 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 133 253 (Polychromatic418967fa.accept_16_9_5_13_1_4972 73 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 133 253 (Polychromatic418967fa.accept_16_8_5_13_1_1021 72 133 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 133 253 (accept_3_3 71 133 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 133 253 (Polychromatic418967fa.accept_13_5_3_6_1_3278 70 133
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 133 253
  (Polychromatic418967fa.accept_9_6_7_1_1_145 69 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 133 253 (accept_3_3 68 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 133 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 67 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 133 253 (Polychromatic418967fa.accept_9_3_7_1_1_143 66 133 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 133 253 (accept_3_3 65 133 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 133 253 (Polychromatic418967fa.accept_14_8_7_1_1_1615 64 133 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 133 253
  (Polychromatic418967fa.accept_17_12_14_15_1_5561 63 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 133 253 (accept_3_3 62 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 133 253 (Polychromatic418967fa.accept_13_9_3_6_1_1661 61 133 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 133 253 (Polychromatic418967fa.accept_9_6_7_1_1_145 60 133 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 133 253 (accept_3_3 59 133 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 133 253 (Polychromatic418967fa.accept_9_4_7_1_1_379
  58 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 133 253
  (Polychromatic418967fa.accept_9_3_7_1_1_143 57 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 133 253 (accept_3_3 56 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 133 253 (Polychromatic418967fa.accept_14_13_7_1_1_1618 55 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 133 253 (Polychromatic418967fa.accept_17_3_14_15_1_5502 54 133 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 133 253 (accept_3_3 53 133 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 133 253 (Polychromatic418967fa.accept_18_16_7_1_1_6332 52 133
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 133 253
  (Polychromatic418967fa.accept_9_6_7_1_1_145 51 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 133 253 (accept_3_3 50 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 133 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 49 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 133 253 (Polychromatic418967fa.accept_9_3_7_1_1_143 48 133 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 133 253 (accept_3_3 47 133 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 133 253 (Polychromatic418967fa.accept_17_12_14_15_1_5561 46 133 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 133 253
  (Polychromatic418967fa.accept_21_3_7_1_1_9521 45 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 133 253 (accept_3_3 44 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 133 253 (Polychromatic418967fa.accept_22_21_1_11_1_13840 43 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 42 133 253 (Polychromatic418967fa.accept_9_6_7_1_1_145 42 133 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 133 253 (accept_3_3 41 133 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 133 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 40 133 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 133 253
  (Polychromatic418967fa.accept_9_3_7_1_1_143 39 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 133 253 (accept_3_3 38 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 133 253 (Polychromatic418967fa.accept_17_3_14_15_1_5502 37 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 133 253 (Polychromatic418967fa.accept_13_10_3_6_1_1003 36 133 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 133 253 (accept_3_3 35 133 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 133 253 (Polychromatic418967fa.accept_14_6_7_1_1_78 34 133 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 133 253
  (Polychromatic418967fa.accept_9_6_7_1_1_145 33 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 133 253 (accept_3_3 32 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 133 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 31 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 133 253 (Polychromatic418967fa.accept_9_3_7_1_1_143 30 133 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 133 253 (accept_3_3 29 133 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 133 253 (Polychromatic418967fa.accept_27_1_25_10_1_15449 28 133 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 133 253
  (Polychromatic418967fa.accept_13_1_3_6_1_158 27 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 133 253 (accept_3_3 26 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 133 253 (Polychromatic418967fa.accept_16_9_5_13_1_4972 25 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 133 253 (Polychromatic418967fa.accept_9_6_7_1_1_145 24 133 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 133 253 (accept_3_3 23 133 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 133 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 22 133 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 133 253
  (Polychromatic418967fa.accept_9_3_7_1_1_143 21 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 133 253 (accept_3_3 20 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 133 253 (Polychromatic418967fa.accept_21_19_7_1_1_3329 19 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 133 253 (Polychromatic418967fa.accept_13_5_3_6_1_3278 18 133 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 133 253 (accept_3_3 17 133 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 133 253 (Polychromatic418967fa.accept_17_16_14_15_1_1250 16
  133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 133 253
  (Polychromatic418967fa.accept_9_6_7_1_1_145 15 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 133 253 (accept_3_3 14 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 133 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 13 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 133 253 (Polychromatic418967fa.accept_9_3_7_1_1_143 12 133 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 133 253 (accept_3_3 11 133 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 133 253 (Polychromatic418967fa.accept_13_10_3_6_1_1003 10 133 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 133 253
  (Polychromatic418967fa.accept_13_9_3_6_1_1661 9 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 133 253 (accept_3_3 8 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  133 253 (Polychromatic418967fa.accept_22_7_1_11_1_10719 7 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 133 253 (Polychromatic418967fa.accept_9_6_7_1_1_145 6 133 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 133 253 (accept_3_3 5 133 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 133 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 4 133 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 133 253
  (Polychromatic418967fa.accept_9_3_7_1_1_143 3 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 133 253 (accept_3_3 2 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  133 253 (Polychromatic418967fa.accept_13_1_3_6_1_158 1 133 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 133
  253)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 122 132 253 (Eq.refl Bool.true) (allA_succ_of_gcd 121 132 253 11 11 12 23 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 120 132 253
  (Polychromatic418967fa.accept_9_3_6_1_1_24 120 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 119 132 253 (accept_3_3 119 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  118 132 253 (Polychromatic418967fa.accept_13_1_2_6_1_515 118 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 117 132 253 (Polychromatic418967fa.accept_7_5_6_1_1_407 117 132 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 132 253 (accept_3_3 116 132 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 132 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 115 132
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 132 253
  (Polychromatic418967fa.accept_7_2_6_1_1_73 114 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 113 132 253 (accept_3_3 113 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  112 132 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 112 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 111 132 253 (Polychromatic418967fa.accept_9_3_6_1_1_24 111 132 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 110 132 253 11 10 12 23 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 109 132 253
  (Polychromatic418967fa.accept_25_9_7_3_1_10010 109 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 108 132 253 (Polychromatic418967fa.accept_13_4_2_6_1_1043 108 132 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 132 253 (accept_3_3 107 132 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 132 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 106 132
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 132 253
  (Polychromatic418967fa.accept_8_1_4_5_1_48 105 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 132 253 (accept_3_3 104 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  103 132 253 (Polychromatic418967fa.accept_7_5_6_1_1_407 103 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 132 253 (Polychromatic418967fa.accept_9_3_6_1_1_24 102 132 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 132 253 (accept_3_3 101 132 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 132 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 100 132
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 99 132 253 11 9 12 23 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 98 132 253 (accept_3_3 98
  132 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 132 253
  (Polychromatic418967fa.accept_8_1_4_5_1_48 97 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 96 132 253 (Polychromatic418967fa.accept_7_5_6_1_1_407 96 132 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 132 253 (accept_3_3 95 132 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 94 132 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 94 132 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 132 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 93
  132 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 132 253 (accept_3_3 92
  132 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 91 132 253
  (Polychromatic418967fa.accept_10_1_2_3_1_1910 91 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 90 132 253 (Polychromatic418967fa.accept_13_12_2_6_1_2396 90 132 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 132 253 (accept_3_3 89 132 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 88 132 253 11 8 12 23 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 87 132 253 (Polychromatic418967fa.accept_13_9_2_6_1_514 87 132 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 132 253 (accept_3_3 86 132 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 85 132 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 85 132 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 132 253
  (Polychromatic418967fa.accept_9_3_6_1_1_24 84 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 132 253 (accept_3_3 83 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 132 253 (Polychromatic418967fa.accept_7_5_6_1_1_407 82 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 132 253 (Polychromatic418967fa.accept_8_1_4_5_1_48 81 132 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 132 253 (accept_3_3 80 132 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 79 132 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 79 132 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 132 253
  (Polychromatic418967fa.accept_15_3_12_13_1_2549 78 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 77 132 253 11 7 12 23 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 76 132 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 76 132 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 132 253
  (Polychromatic418967fa.accept_7_5_6_1_1_407 75 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 132 253 (accept_3_3 74 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 132 253 (Polychromatic418967fa.accept_8_1_4_5_1_48 73 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 132 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 72 132 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 132 253 (accept_3_3 71 132 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 70 132 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 70 132 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 132 253
  (Polychromatic418967fa.accept_13_4_2_6_1_1043 69 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 132 253 (accept_3_3 68 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 132 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 67 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_gcd 66 132 253 11 6 12 23 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (allA_succ_of_accept 65 132 253 (accept_3_3 65 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 64 132 253 (Polychromatic418967fa.accept_13_12_2_6_1_2396 64 132 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 132 253 (Polychromatic418967fa.accept_14_7_6_1_1_1656 63 132
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 132 253 (accept_3_3 62 132
  253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 61 132 253
  (Polychromatic418967fa.accept_7_5_6_1_1_407 61 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 60 132 253 (Polychromatic418967fa.accept_13_8_2_6_1_2385 60 132 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 132 253 (accept_3_3 59 132 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 58 132 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 58 132 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 132 253 (Polychromatic418967fa.accept_8_1_4_5_1_48 57
  132 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 132 253 (accept_3_3 56
  132 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 55 132 253 11 5 12 23 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 54 132 253
  (Polychromatic418967fa.accept_7_5_6_1_1_407 54 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 132 253 (accept_3_3 53 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 132 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 52 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 132 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 51 132 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 132 253 (accept_3_3 50 132 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 132 253 (Polychromatic418967fa.accept_8_1_4_5_1_48 49 132 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 132 253
  (Polychromatic418967fa.accept_9_3_6_1_1_24 48 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 132 253 (accept_3_3 47 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 132 253 (Polychromatic418967fa.accept_15_1_12_13_1_944 46 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 132 253 (Polychromatic418967fa.accept_10_5_2_3_1_239 45 132 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 44 132 253 11 4 12 23 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 43 132 253
  (Polychromatic418967fa.accept_9_7_6_1_1_709 43 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 42 132 253 (Polychromatic418967fa.accept_17_8_13_15_1_2143 42 132 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 132 253 (accept_3_3 41 132 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 132 253 (Polychromatic418967fa.accept_7_5_6_1_1_407 40 132 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 132 253
  (Polychromatic418967fa.accept_9_3_6_1_1_24 39 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 132 253 (accept_3_3 38 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 132 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 37 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 132 253 (Polychromatic418967fa.accept_13_10_2_6_1_1044 36 132 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 132 253 (accept_3_3 35 132 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 132 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 34 132 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 33 132 253 11 3 12 23 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 32 132 253 (accept_3_3 32
  132 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 132 253
  (Polychromatic418967fa.accept_9_4_6_1_1_393 31 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 30 132 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 30 132 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 132 253 (accept_3_3 29 132 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 28 132 253 (Polychromatic418967fa.accept_16_12_4_13_1_3827 28 132 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 132 253
  (Polychromatic418967fa.accept_13_1_2_6_1_515 27 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 132 253 (accept_3_3 26 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 132 253 (Polychromatic418967fa.accept_8_1_4_5_1_48 25 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 132 253 (Polychromatic418967fa.accept_16_8_4_13_1_1014 24 132 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 132 253 (accept_3_3 23 132 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 22 132 253 11 2 12 23 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 21 132 253 (Polychromatic418967fa.accept_9_3_6_1_1_24 21
  132 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 132 253 (accept_3_3 20
  132 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 132 253
  (Polychromatic418967fa.accept_7_5_6_1_1_407 19 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 18 132 253 (Polychromatic418967fa.accept_15_3_12_13_1_2549 18 132 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 132 253 (accept_3_3 17 132 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 132 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 16 132 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 132 253
  (Polychromatic418967fa.accept_10_5_2_3_1_239 15 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 132 253 (accept_3_3 14 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 132 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 13 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 132 253 (Polychromatic418967fa.accept_7_5_6_1_1_407 12 132 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_gcd 11 132 253 11 1 12 23 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true) (allA_succ_of_accept 10 132 253
  (Polychromatic418967fa.accept_13_10_2_6_1_1044 10 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 9 132 253 (Polychromatic418967fa.accept_7_2_6_1_1_73 9 132 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 132 253 (accept_3_3 8 132 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 7 132 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 7 132 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 132 253 (Polychromatic418967fa.accept_16_6_4_13_1_3841
  6 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 132 253 (accept_3_3 5
  132 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4 132 253
  (Polychromatic418967fa.accept_9_4_6_1_1_393 4 132 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 3 132 253 (Polychromatic418967fa.accept_9_3_6_1_1_24 3 132 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 132 253 (accept_3_3 2 132 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 1 132 253 (Polychromatic418967fa.accept_8_1_4_5_1_48 1 132 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 132
  253))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 123 131 253 (Eq.refl Bool.true) (allA_of_3_1 123 131 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ' 124 130 253 (Eq.refl Bool.true) (allA_succ_of_accept 123 130 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 123 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 122 130 253 (accept_3_3 122 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  121 130 253 (Polychromatic418967fa.accept_15_1_10_13_1_939 121 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 120 130 253 (Polychromatic418967fa.accept_9_3_4_1_1_22 120 130 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 130 253 (accept_3_3 119 130 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 118 130 253 (Polychromatic418967fa.accept_17_16_11_15_1_4353 118
  130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 117 130 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 117 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 116 130 253 (accept_3_3 116 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  115 130 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 115 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 114 130 253 (Polychromatic418967fa.accept_9_6_4_1_1_390 114 130 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 130 253 (accept_3_3 113 130 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 130 253 (Polychromatic418967fa.accept_12_4_10_1_1_706 112 130
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 130 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 111 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 110 130 253 (accept_3_3 110 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  109 130 253 (Polychromatic418967fa.accept_14_11_4_1_1_4255 109 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 108 130 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 108 130 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 130 253 (accept_3_3 107 130 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 130 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 106 130
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 130 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 105 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 130 253 (accept_3_3 104 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  103 130 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 103 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 130 253 (Polychromatic418967fa.accept_9_3_4_1_1_22 102 130 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 130 253 (accept_3_3 101 130 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 130 253 (Polychromatic418967fa.accept_12_4_10_1_1_706 100 130
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 130 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 99 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 130 253 (accept_3_3 98 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 130 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 97 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 130 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 96 130 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 130 253 (accept_3_3 95 130 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 94 130 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 94 130 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 130 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 93 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 130 253 (accept_3_3 92 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 130 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 91 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 130 253 (Polychromatic418967fa.accept_17_5_11_15_1_5445 90 130 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 130 253 (accept_3_3 89 130 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 130 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 88 130 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 130 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 87 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 130 253 (accept_3_3 86 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 130 253 (Polychromatic418967fa.accept_16_5_2_13_1_1007 85 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 130 253 (Polychromatic418967fa.accept_9_3_4_1_1_22 84 130 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 130 253 (accept_3_3 83 130 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 82 130 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 82 130 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 130 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 81 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 130 253 (accept_3_3 80 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 130 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 79 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 130 253 (Polychromatic418967fa.accept_9_6_4_1_1_390 78 130 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 130 253 (accept_3_3 77 130 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 130 253 (Polychromatic418967fa.accept_12_4_10_1_1_706 76 130 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 130 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 75 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 130 253 (accept_3_3 74 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 130 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 73 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 130 253 (Polychromatic418967fa.accept_15_12_10_13_1_4497 72 130 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 130 253 (accept_3_3 71 130 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 130 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 70 130 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 130 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 69 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 130 253 (accept_3_3 68 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 130 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 67 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 130 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 66 130 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 130 253 (accept_3_3 65 130 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 130 253 (Polychromatic418967fa.accept_12_4_10_1_1_706 64 130 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 130 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 63 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 130 253 (accept_3_3 62 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 130 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 61 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 130 253 (Polychromatic418967fa.accept_9_6_4_1_1_390 60 130 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 130 253 (accept_3_3 59 130 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 130 253 (Polychromatic418967fa.accept_22_14_20_11_1_12230 58 130 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 130 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 57 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 130 253 (accept_3_3 56 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 130 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 55 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 130 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 54 130 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 130 253 (accept_3_3 53 130 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 130 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 52 130 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 130 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 51 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 130 253 (accept_3_3 50 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 130 253 (Polychromatic418967fa.accept_15_4_10_13_1_2565 49 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 130 253 (Polychromatic418967fa.accept_9_3_4_1_1_22 48 130 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 130 253 (accept_3_3 47 130 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 130 253 (Polychromatic418967fa.accept_15_1_10_13_1_939 46 130 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 130 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 45 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 130 253 (accept_3_3 44 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 130 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 130 253 (Polychromatic418967fa.accept_9_6_4_1_1_390 42 130 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 130 253 (accept_3_3 41 130 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 130 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 40 130 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 130 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 39 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 130 253 (accept_3_3 38 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 130 253 (Polychromatic418967fa.accept_16_5_2_13_1_1007 37 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 130 253 (Polychromatic418967fa.accept_22_14_20_11_1_12230 36 130 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 130 253 (accept_3_3 35 130 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 130 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 34 130 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 130 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 33 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 130 253 (accept_3_3 32 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 130 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 130 253 (Polychromatic418967fa.accept_9_3_4_1_1_22 30 130 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 130 253 (accept_3_3 29 130 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 130 253 (Polychromatic418967fa.accept_12_4_10_1_1_706 28 130 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 130 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 27 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 130 253 (accept_3_3 26 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 130 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 25 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 130 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 24 130 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 130 253 (accept_3_3 23 130 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 130 253 (Polychromatic418967fa.accept_17_5_11_15_1_5445 22 130 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 130 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 21 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 130 253 (accept_3_3 20 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 130 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 19 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 130 253 (Polychromatic418967fa.accept_15_3_10_13_1_2605 18 130 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 130 253 (accept_3_3 17 130 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 16 130 253 (Polychromatic418967fa.accept_9_7_4_1_1_391 16 130 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 130 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 15 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 130 253 (accept_3_3 14 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 130 253 (Polychromatic418967fa.accept_17_13_11_15_1_5556 13 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 130 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 12 130 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 130 253 (accept_3_3 11 130 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 130 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 10 130 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 130 253
  (Polychromatic418967fa.accept_6_3_4_1_1_8 9 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 130 253 (accept_3_3 8 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  130 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 130 253 (Polychromatic418967fa.accept_9_6_4_1_1_390 6 130 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 130 253 (accept_3_3 5 130 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 130 253 (Polychromatic418967fa.accept_12_4_10_1_1_706 4 130 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 130 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 3 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 130 253 (accept_3_3 2 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  130 253 (Polychromatic418967fa.accept_15_1_10_13_1_939 1 130 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 130
  253))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 125 129 253 (Eq.refl Bool.true) (allA_succ_of_accept 124 129 253
  (Polychromatic418967fa.accept_6_4_3_1_1_57 124 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 123 129 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 123 129 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 122 129 253 (accept_3_3 122 129 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 121 129 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 121 129 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 120 129 253
  (Polychromatic418967fa.accept_18_12_3_1_1_3685 120 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 119 129 253 (accept_3_3 119 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 118 129 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 118 129 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 117 129 253 (Polychromatic418967fa.accept_7_5_3_1_1_424 117 129
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 129 253 (accept_3_3 116 129
  253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 129 253
  (Polychromatic418967fa.accept_9_7_3_1_1_386 115 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 114 129 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 114 129 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 129 253 (accept_3_3 113 129 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 112 129 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 112 129 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 129 253
  (Polychromatic418967fa.accept_12_3_9_1_1_290 111 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 110 129 253 (accept_3_3 110 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  109 129 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 109 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 108 129 253 (Polychromatic418967fa.accept_8_4_1_5_1_186 108 129 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 129 253 (accept_3_3 107 129 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 129 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 106 129
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 129 253
  (Polychromatic418967fa.accept_9_6_3_1_1_155 105 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 129 253 (accept_3_3 104 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  103 129 253 (Polychromatic418967fa.accept_7_5_3_1_1_424 103 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 129 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 102 129 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 129 253 (accept_3_3 101 129 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 129 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 100 129
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 129 253
  (Polychromatic418967fa.accept_12_3_9_1_1_290 99 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 129 253 (accept_3_3 98 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 129 253 (Polychromatic418967fa.accept_9_7_3_1_1_386 97 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 129 253 (Polychromatic418967fa.accept_7_5_3_1_1_424 96 129 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 129 253 (accept_3_3 95 129 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 94 129 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 94 129 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 129 253
  (Polychromatic418967fa.accept_7_2_3_1_1_10 93 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 129 253 (accept_3_3 92 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 129 253 (Polychromatic418967fa.accept_21_7_3_1_1_3321 91 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 129 253 (Polychromatic418967fa.accept_17_5_10_15_1_5574 90 129 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 129 253 (accept_3_3 89 129 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 129 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 88 129 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 129 253
  (Polychromatic418967fa.accept_9_6_3_1_1_155 87 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 129 253 (accept_3_3 86 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 129 253 (Polychromatic418967fa.accept_9_4_3_1_1_154 85 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 129 253 (Polychromatic418967fa.accept_8_4_1_5_1_186 84 129 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 129 253 (accept_3_3 83 129 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 82 129 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 82 129 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 129 253
  (Polychromatic418967fa.accept_7_4_3_1_1_87 81 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 129 253 (accept_3_3 80 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 129 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 79 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 129 253 (Polychromatic418967fa.accept_9_6_3_1_1_155 78 129 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 129 253 (accept_3_3 77 129 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 76 129 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 76 129 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 129 253
  (Polychromatic418967fa.accept_7_5_3_1_1_424 75 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 129 253 (accept_3_3 74 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 129 253 (Polychromatic418967fa.accept_16_9_1_13_1_1850 73 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 129 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 72 129 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 129 253 (accept_3_3 71 129 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 70 129 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 70 129 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 129 253
  (Polychromatic418967fa.accept_9_6_3_1_1_155 69 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 129 253 (accept_3_3 68 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 129 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 67 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 129 253 (Polychromatic418967fa.accept_10_6_9_3_1_935 66 129 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 129 253 (accept_3_3 65 129 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 129 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 64 129 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 129 253
  (Polychromatic418967fa.accept_12_3_9_1_1_290 63 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 129 253 (accept_3_3 62 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 129 253 (Polychromatic418967fa.accept_7_5_3_1_1_424 61 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 129 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 60 129 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 129 253 (accept_3_3 59 129 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 58 129 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 58 129 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 129 253
  (Polychromatic418967fa.accept_13_5_12_6_1_508 57 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 129 253 (accept_3_3 56 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 129 253 (Polychromatic418967fa.accept_17_4_10_15_1_5444 55 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 129 253 (Polychromatic418967fa.accept_7_5_3_1_1_424 54 129 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 129 253 (accept_3_3 53 129 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 129 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 52 129 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 129 253
  (Polychromatic418967fa.accept_7_2_3_1_1_10 51 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 129 253 (accept_3_3 50 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 129 253 (Polychromatic418967fa.accept_9_4_3_1_1_154 49 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 129 253 (Polychromatic418967fa.accept_15_3_9_13_1_1681 48 129 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 129 253 (accept_3_3 47 129 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 129 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 46 129 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 129 253
  (Polychromatic418967fa.accept_18_9_3_1_1_2559 45 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 129 253 (accept_3_3 44 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 129 253 (Polychromatic418967fa.accept_9_7_3_1_1_386 43 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 129 253 (Polychromatic418967fa.accept_9_6_3_1_1_155 42 129 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 129 253 (accept_3_3 41 129 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 129 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 129 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 129 253
  (Polychromatic418967fa.accept_7_4_3_1_1_87 39 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 129 253 (accept_3_3 38 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 129 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 37 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 129 253 (Polychromatic418967fa.accept_8_4_1_5_1_186 36 129 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 129 253 (accept_3_3 35 129 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 34 129 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 34 129 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 129 253
  (Polychromatic418967fa.accept_7_5_3_1_1_424 33 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 129 253 (accept_3_3 32 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 129 253 (Polychromatic418967fa.accept_9_4_3_1_1_154 31 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 129 253 (Polychromatic418967fa.accept_7_2_3_1_1_10 30 129 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 129 253 (accept_3_3 29 129 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 129 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 129 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 129 253
  (Polychromatic418967fa.accept_12_3_9_1_1_290 27 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 26 129 253 (accept_3_3 26 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  25 129 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 25 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 24 129 253 (Polychromatic418967fa.accept_9_6_3_1_1_155 24 129 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 129 253 (accept_3_3 23 129 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 22 129 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 22 129 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 129 253
  (Polychromatic418967fa.accept_16_5_1_13_1_1053 21 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 129 253 (accept_3_3 20 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 129 253 (Polychromatic418967fa.accept_7_5_3_1_1_424 19 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 129 253 (Polychromatic418967fa.accept_7_4_3_1_1_87 18 129 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 129 253 (accept_3_3 17 129 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 129 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 129 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 129 253
  (Polychromatic418967fa.accept_9_6_3_1_1_155 15 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 129 253 (accept_3_3 14 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 129 253 (Polychromatic418967fa.accept_9_4_3_1_1_154 13 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 129 253 (Polychromatic418967fa.accept_7_5_3_1_1_424 12 129 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 129 253 (accept_3_3 11 129 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 129 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 10 129 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 129 253
  (Polychromatic418967fa.accept_7_2_3_1_1_10 9 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 129 253 (accept_3_3 8 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  129 253 (Polychromatic418967fa.accept_9_7_3_1_1_386 7 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 129 253 (Polychromatic418967fa.accept_9_6_3_1_1_155 6 129 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 129 253 (accept_3_3 5 129 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 129 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 129 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 129 253
  (Polychromatic418967fa.accept_12_3_9_1_1_290 3 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 129 253 (accept_3_3 2 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  129 253 (Polychromatic418967fa.accept_22_1_19_11_1_12229 1 129 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 129
  253)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ' 126 128 253 (Eq.refl Bool.true) (allA_of_3_1 126 128 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allB_succ 127 253 (allA_succ_of_accept 126 127 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 126 127 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 125 127 253 (accept_3_3 125 127 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 124 127 253 (Polychromatic418967fa.accept_10_4_7_3_1_54 124 127
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 123 127 253
  (Polychromatic418967fa.accept_19_9_13_6_1_7198 123 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 122 127 253 (accept_3_3 122 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 121 127 253 (Polychromatic418967fa.accept_13_4_10_6_1_989 121 127 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 120 127 253
  (Polychromatic418967fa.accept_13_3_10_6_1_2382 120 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 119 127 253 (accept_3_3 119 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 118 127 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 118 127 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 117 127 253 (Polychromatic418967fa.accept_22_7_17_11_1_12227 117
  127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 127 253 (accept_3_3 116
  127 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 115 127 253
  (Polychromatic418967fa.accept_10_5_7_3_1_561 115 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 114 127 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 114 127 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 127 253 (accept_3_3 113 127 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 112 127 253 (Polychromatic418967fa.accept_17_10_8_15_1_8104 112 127 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 127 253
  (Polychromatic418967fa.accept_15_6_7_13_1_1666 111 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 110 127 253 (accept_3_3 110 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 109 127 253 (Polychromatic418967fa.accept_13_5_10_6_1_2361 109 127 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 127 253
  (Polychromatic418967fa.accept_13_4_10_6_1_989 108 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 107 127 253 (accept_3_3 107 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  106 127 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 106 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 105 127 253 (Polychromatic418967fa.accept_10_5_7_3_1_561 105 127 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 127 253 (accept_3_3 104 127 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 127 253 (Polychromatic418967fa.accept_13_12_10_6_1_3212 103
  127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 127 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 102 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 101 127 253 (accept_3_3 101 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  100 127 253 (Polychromatic418967fa.accept_13_9_10_6_1_1028 100 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 99 127 253 (Polychromatic418967fa.accept_15_9_7_13_1_1664 99 127 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 127 253 (accept_3_3 98 127 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 127 253
  (Polychromatic418967fa.accept_19_2_13_6_1_1978 97 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 96 127 253 (Polychromatic418967fa.accept_10_6_7_3_1_547 96 127 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 127 253 (accept_3_3 95 127 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 94 127 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 94 127 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 127 253
  (Polychromatic418967fa.accept_13_2_10_6_1_1676 93 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 127 253 (accept_3_3 92 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 127 253 (Polychromatic418967fa.accept_17_6_8_15_1_10655 91 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 127 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 90 127 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 127 253 (accept_3_3 89 127 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 88 127 253 (Polychromatic418967fa.accept_19_12_13_6_1_7130 88 127 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 127 253
  (Polychromatic418967fa.accept_13_9_10_6_1_1028 87 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 127 253 (accept_3_3 86 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 127 253 (Polychromatic418967fa.accept_10_5_7_3_1_561 85 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 127 253 (Polychromatic418967fa.accept_10_4_7_3_1_54 84 127 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 127 253 (accept_3_3 83 127 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 82 127 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 82 127 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 127 253
  (Polychromatic418967fa.accept_13_3_10_6_1_2382 81 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 127 253 (accept_3_3 80 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 127 253 (Polychromatic418967fa.accept_22_13_17_11_1_5908 79 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 78 127 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 78 127 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 127 253 (accept_3_3 77 127 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 127 253 (Polychromatic418967fa.accept_10_6_7_3_1_547 76 127
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 127 253
  (Polychromatic418967fa.accept_10_5_7_3_1_561 75 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 127 253 (accept_3_3 74 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 127 253 (Polychromatic418967fa.accept_22_7_17_11_1_12227 73 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 72 127 253 (Polychromatic418967fa.accept_19_15_13_6_1_8636 72 127 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 127 253 (accept_3_3 71 127 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 127 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 70
  127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 127 253
  (Polychromatic418967fa.accept_13_4_10_6_1_989 69 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 127 253 (accept_3_3 68 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 127 253 (Polychromatic418967fa.accept_13_2_10_6_1_1676 67 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 127 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 127 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 127 253 (accept_3_3 65 127 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 64 127 253 (Polychromatic418967fa.accept_10_4_7_3_1_54 64 127 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 127 253
  (Polychromatic418967fa.accept_24_15_7_13_1_13690 63 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 127 253 (accept_3_3 62 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 127 253 (Polychromatic418967fa.accept_13_9_10_6_1_1028 61 127 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 127 253 (Polychromatic418967fa.accept_16_12_15_13_1_3872 60
  127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 127 253 (accept_3_3 59
  127 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 127 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 58 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 57 127 253 (Polychromatic418967fa.accept_13_5_10_6_1_2361 57 127 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 127 253 (accept_3_3 56 127 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 55 127 253 (Polychromatic418967fa.accept_10_5_7_3_1_561 55 127 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 127 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 54 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 127 253 (accept_3_3 53 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 127 253 (Polychromatic418967fa.accept_28_24_15_1_1_15448 52 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 51 127 253 (Polychromatic418967fa.accept_13_12_10_6_1_3212 51 127 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 127 253 (accept_3_3 50 127 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 49 127 253
  (Polychromatic418967fa.accept_19_11_13_6_1_5817 49 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 127 253 (Polychromatic418967fa.accept_13_9_10_6_1_1028 48 127 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 127 253 (accept_3_3 47 127 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 127 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 46 127 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 127 253
  (Polychromatic418967fa.accept_10_5_7_3_1_561 45 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 127 253 (accept_3_3 44 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 127 253 (Polychromatic418967fa.accept_13_4_10_6_1_989 43 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 127 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 127 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 127 253 (accept_3_3 41 127 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 127 253 (Polychromatic418967fa.accept_17_6_8_15_1_10655 40 127 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 127 253
  (Polychromatic418967fa.accept_15_9_7_13_1_1664 39 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 127 253 (accept_3_3 38 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 127 253 (Polychromatic418967fa.accept_22_15_17_11_1_10729 37 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 36 127 253 (Polychromatic418967fa.accept_10_6_7_3_1_547 36 127 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 127 253 (accept_3_3 35 127 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 127 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 127 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 127 253
  (Polychromatic418967fa.accept_25_8_2_3_1_15447 33 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 127 253 (accept_3_3 32 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 127 253 (Polychromatic418967fa.accept_13_5_10_6_1_2361 31 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 127 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 127 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 127 253 (accept_3_3 29 127 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 127 253 (Polychromatic418967fa.accept_13_2_10_6_1_1676 28 127 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 127 253
  (Polychromatic418967fa.accept_17_10_8_15_1_8104 27 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 127 253 (accept_3_3 26 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 127 253 (Polychromatic418967fa.accept_10_5_7_3_1_561 25 127 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 127 253 (Polychromatic418967fa.accept_10_4_7_3_1_54 24 127 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 127 253 (accept_3_3 23 127 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 127 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 22
  127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 127 253
  (Polychromatic418967fa.accept_15_6_7_13_1_1666 21 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 127 253 (accept_3_3 20 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 127 253 (Polychromatic418967fa.accept_16_3_15_13_1_2825 19 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 127 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 127 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 127 253 (accept_3_3 17 127 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 127 253 (Polychromatic418967fa.accept_10_6_7_3_1_547 16 127 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 127 253
  (Polychromatic418967fa.accept_10_5_7_3_1_561 15 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 127 253 (accept_3_3 14 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 127 253 (Polychromatic418967fa.accept_17_13_8_15_1_8135 13 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 127 253 (Polychromatic418967fa.accept_13_12_10_6_1_3212 12 127 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 127 253 (accept_3_3 11 127 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 127 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 127 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 127 253
  (Polychromatic418967fa.accept_13_9_10_6_1_1028 9 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 127 253 (accept_3_3 8 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  127 253 (Polychromatic418967fa.accept_19_7_13_6_1_1914 7 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 127 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 127 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 127 253 (accept_3_3 5 127 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 127 253 (Polychromatic418967fa.accept_10_4_7_3_1_54 4 127 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 127 253
  (Polychromatic418967fa.accept_13_3_10_6_1_2382 3 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 127 253 (accept_3_3 2 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  127 253 (Polychromatic418967fa.accept_24_1_7_13_1_11961 1 127 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 127
  253)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 126 253 (allA_succ_of_accept 125 126 253 (accept_3_3 125 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 124 126 253 (Polychromatic418967fa.accept_13_7_9_6_1_148 124 126 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 123 126 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 123 126
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 122 126 253 (accept_3_3 122 126
  253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 121 126 253
  (Polychromatic418967fa.accept_13_4_9_6_1_2376 121 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 120 126 253 (Polychromatic418967fa.accept_13_3_9_6_1_502 120 126 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 126 253 (accept_3_3 119 126 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 118 126 253 (Polychromatic418967fa.accept_10_8_6_3_1_1394 118 126 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 117 126 253
  (Polychromatic418967fa.accept_10_7_6_3_1_927 117 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 116 126 253 (accept_3_3 116 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  115 126 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 115 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 114 126 253 (Polychromatic418967fa.accept_13_10_9_6_1_1026 114 126 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 113 126 253 (accept_3_3 113 126 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 112 126 253 (Polychromatic418967fa.accept_15_7_6_13_1_936 112 126
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 111 126 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 111 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 110 126 253 (accept_3_3 110 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  109 126 253 (Polychromatic418967fa.accept_10_9_6_3_1_545 109 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 108 126 253 (Polychromatic418967fa.accept_10_8_6_3_1_1394 108 126 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 107 126 253 (accept_3_3 107 126 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 106 126 253 (Polychromatic418967fa.accept_13_2_9_6_1_501 106 126
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 105 126 253
  (Polychromatic418967fa.accept_13_1_9_6_1_146 105 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 104 126 253 (accept_3_3 104 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  103 126 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 103 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 102 126 253 (Polychromatic418967fa.accept_25_2_1_3_1_15446 102 126 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 101 126 253 (accept_3_3 101 126 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 100 126 253 (Polychromatic418967fa.accept_27_19_18_10_1_13510 100
  126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 99 126 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 99 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 98 126 253 (accept_3_3 98 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  97 126 253 (Polychromatic418967fa.accept_10_7_6_3_1_927 97 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 96 126 253 (Polychromatic418967fa.accept_27_15_18_10_1_15445 96 126 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 95 126 253 (accept_3_3 95 126 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 94 126 253 (Polychromatic418967fa.accept_13_3_9_6_1_502 94 126
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 93 126 253
  (Polychromatic418967fa.accept_13_2_9_6_1_501 93 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 92 126 253 (accept_3_3 92 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  91 126 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 91 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 90 126 253 (Polychromatic418967fa.accept_16_10_14_13_1_1870 90 126 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 89 126 253 (accept_3_3 89 126 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 88 126 253 (Polychromatic418967fa.accept_10_8_6_3_1_1394 88 126
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 87 126 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 87 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 86 126 253 (accept_3_3 86 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  85 126 253 (Polychromatic418967fa.accept_13_7_9_6_1_148 85 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 84 126 253 (Polychromatic418967fa.accept_19_8_12_6_1_1976 84 126 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 83 126 253 (accept_3_3 83 126 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 82 126 253 (Polychromatic418967fa.accept_13_4_9_6_1_2376 82 126
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 81 126 253
  (Polychromatic418967fa.accept_13_3_9_6_1_502 81 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 80 126 253 (accept_3_3 80 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  79 126 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 79 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 78 126 253 (Polychromatic418967fa.accept_10_8_6_3_1_1394 78 126 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 77 126 253 (accept_3_3 77 126 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 76 126 253 (Polychromatic418967fa.accept_27_22_18_10_1_15444 76
  126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 75 126 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 75 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 74 126 253 (accept_3_3 74 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  73 126 253 (Polychromatic418967fa.accept_17_5_7_15_1_1230 73 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 72 126 253 (Polychromatic418967fa.accept_13_7_9_6_1_148 72 126 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 71 126 253 (accept_3_3 71 126 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 70 126 253 (Polychromatic418967fa.accept_17_2_7_15_1_5525 70 126
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 126 253
  (Polychromatic418967fa.accept_10_9_6_3_1_545 69 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 68 126 253 (accept_3_3 68 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  67 126 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 67 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 66 126 253 (Polychromatic418967fa.accept_13_1_9_6_1_146 66 126 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 126 253 (accept_3_3 65 126 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 64 126 253 (Polychromatic418967fa.accept_15_4_6_13_1_956 64 126
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 126 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 63 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 62 126 253 (accept_3_3 62 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  61 126 253 (Polychromatic418967fa.accept_19_4_12_6_1_11409 61 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 60 126 253 (Polychromatic418967fa.accept_17_9_7_15_1_4346 60 126 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 126 253 (accept_3_3 59 126 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 126 253 (Polychromatic418967fa.accept_10_8_6_3_1_1394 58 126
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 126 253
  (Polychromatic418967fa.accept_10_7_6_3_1_927 57 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 126 253 (accept_3_3 56 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 126 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 55 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 126 253 (Polychromatic418967fa.accept_13_2_9_6_1_501 54 126 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 126 253 (accept_3_3 53 126 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 52 126 253 (Polychromatic418967fa.accept_15_7_6_13_1_936 52 126
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 126 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 51 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 126 253 (accept_3_3 50 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 126 253 (Polychromatic418967fa.accept_10_9_6_3_1_545 49 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 126 253 (Polychromatic418967fa.accept_10_8_6_3_1_1394 48 126 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 126 253 (accept_3_3 47 126 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 46 126 253 (Polychromatic418967fa.accept_13_7_9_6_1_148 46 126
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 126 253
  (Polychromatic418967fa.accept_24_21_6_13_1_15443 45 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 44 126 253 (accept_3_3 44 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 43 126 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 43 126 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 126 253 (Polychromatic418967fa.accept_13_3_9_6_1_502 42 126
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 126 253 (accept_3_3 41 126
  253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 40 126 253
  (Polychromatic418967fa.accept_13_1_9_6_1_146 40 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 39 126 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 39 126 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 126 253 (accept_3_3 38 126 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 37 126 253 (Polychromatic418967fa.accept_10_7_6_3_1_927 37 126 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 126 253
  (Polychromatic418967fa.accept_13_10_9_6_1_1026 36 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 126 253 (accept_3_3 35 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 126 253 (Polychromatic418967fa.accept_15_4_6_13_1_956 34 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 126 253 (Polychromatic418967fa.accept_13_7_9_6_1_148 33 126 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 126 253 (accept_3_3 32 126 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 31 126 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 31 126 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 126 253
  (Polychromatic418967fa.accept_13_4_9_6_1_2376 30 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 126 253 (accept_3_3 29 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 126 253 (Polychromatic418967fa.accept_10_8_6_3_1_1394 28 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 126 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 27 126 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 126 253 (accept_3_3 26 126 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 126 253 (Polychromatic418967fa.accept_27_25_18_10_1_15442 25 126 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 126 253
  (Polychromatic418967fa.accept_22_2_16_11_1_12283 24 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 23 126 253 (accept_3_3 23 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 22 126 253 (Polychromatic418967fa.accept_15_7_6_13_1_936 22 126 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 126 253 (Polychromatic418967fa.accept_19_2_12_6_1_5816 21 126
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 126 253 (accept_3_3 20 126
  253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 19 126 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 19 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 18 126 253 (Polychromatic418967fa.accept_10_8_6_3_1_1394 18 126 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 126 253 (accept_3_3 17 126 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 16 126 253 (Polychromatic418967fa.accept_13_3_9_6_1_502 16 126 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 126 253
  (Polychromatic418967fa.accept_4_3_2_1_1_50 15 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 126 253 (accept_3_3 14 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 126 253 (Polychromatic418967fa.accept_19_13_12_6_1_11362 13 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 12 126 253 (Polychromatic418967fa.accept_24_12_6_13_1_13703 12 126 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 126 253 (accept_3_3 11 126 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 10 126 253
  (Polychromatic418967fa.accept_13_10_9_6_1_1026 10 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 9 126 253 (Polychromatic418967fa.accept_10_9_6_3_1_545 9 126 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 126 253 (accept_3_3 8 126 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 7 126 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 7 126 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 126 253
  (Polychromatic418967fa.accept_22_6_16_11_1_12282 6 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 5 126 253 (accept_3_3 5 126 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 4 126 253 (Polychromatic418967fa.accept_13_4_9_6_1_2376 4 126 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 126 253 (Polychromatic418967fa.accept_4_3_2_1_1_50 3 126 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 126 253 (accept_3_3 2 126 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1 126 253 (Polychromatic418967fa.accept_13_1_9_6_1_146 1
  126 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 126
  253))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 125 253 (allA_of_3_1 125 125 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allB_succ 124 253
  (allA_succ_of_accept 123 124 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 123 124 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 122 124 253 (accept_3_3 122 124 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 121 124 253 (Polychromatic418967fa.accept_8_1_4_5_1_48 121 124 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 120 124 253
  (Polychromatic418967fa.accept_9_3_7_1_1_143 120 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 119 124 253 (accept_3_3 119 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  118 124 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 118 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 117 124 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 117 124 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 124 253 (accept_3_3 116 124 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 115 124 253 (Polychromatic418967fa.accept_7_3_5_1_1_72 115 124 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 124 253
  (Polychromatic418967fa.accept_9_6_7_1_1_145 114 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 113 124 253 (accept_3_3 113 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  112 124 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 112 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 111 124 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 111 124 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 124 253 (accept_3_3 110 124 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 109 124 253 (Polychromatic418967fa.accept_7_4_5_1_1_418 109 124 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 124 253
  (Polychromatic418967fa.accept_7_3_5_1_1_72 108 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 107 124 253 (accept_3_3 107 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  106 124 253 (Polychromatic418967fa.accept_12_10_4_1_1_1843 106 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 105 124 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 105 124 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 124 253 (accept_3_3 104 124 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 124 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 103 124
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 124 253
  (Polychromatic418967fa.accept_7_4_5_1_1_418 102 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 101 124 253 (accept_3_3 101 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  100 124 253 (Polychromatic418967fa.accept_13_9_7_6_1_1673 100 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 99 124 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 99 124 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 124 253 (accept_3_3 98 124 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 97 124 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 97 124 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 124 253
  (Polychromatic418967fa.accept_9_6_7_1_1_145 96 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 124 253 (accept_3_3 95 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  94 124 253 (Polychromatic418967fa.accept_7_3_5_1_1_72 94 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 124 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 93 124 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 124 253 (accept_3_3 92 124 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 91 124 253 (Polychromatic418967fa.accept_19_15_10_6_1_7169 91 124 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 124 253
  (Polychromatic418967fa.accept_7_6_5_1_1_416 90 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 124 253 (accept_3_3 89 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  88 124 253 (Polychromatic418967fa.accept_7_4_5_1_1_418 88 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 124 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 87 124 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 124 253 (accept_3_3 86 124 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 85 124 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 85 124 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 124 253
  (Polychromatic418967fa.accept_9_3_7_1_1_143 84 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 124 253 (accept_3_3 83 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 124 253 (Polychromatic418967fa.accept_12_10_4_1_1_1843 82 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 124 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 81 124 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 124 253 (accept_3_3 80 124 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 79 124 253 (Polychromatic418967fa.accept_10_9_4_3_1_539 79 124 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 124 253
  (Polychromatic418967fa.accept_9_6_7_1_1_145 78 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 124 253 (accept_3_3 77 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 124 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 76 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 124 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 75 124 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 124 253 (accept_3_3 74 124 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 124 253 (Polychromatic418967fa.accept_7_3_5_1_1_72 73 124 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 124 253
  (Polychromatic418967fa.accept_16_8_12_13_1_3851 72 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 124 253 (accept_3_3 71 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 124 253 (Polychromatic418967fa.accept_12_10_4_1_1_1843 70 124 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 124 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 69 124 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 124 253 (accept_3_3 68 124 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 124 253 (Polychromatic418967fa.accept_7_4_5_1_1_418
  67 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 66 124 253
  (Polychromatic418967fa.accept_7_3_5_1_1_72 66 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 65 124 253 (accept_3_3 65 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  64 124 253 (Polychromatic418967fa.accept_13_12_7_6_1_1015 64 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 63 124 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 63 124 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 62 124 253 (accept_3_3 62 124 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 61 124 253 (Polychromatic418967fa.accept_13_9_7_6_1_1673 61 124 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 124 253
  (Polychromatic418967fa.accept_7_4_5_1_1_418 60 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 59 124 253 (accept_3_3 59 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  58 124 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 58 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 57 124 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 57 124 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 56 124 253 (accept_3_3 56 124 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 55 124 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 55 124 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 54 124 253
  (Polychromatic418967fa.accept_15_9_4_13_1_4482 54 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 53 124 253 (accept_3_3 53 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  52 124 253 (Polychromatic418967fa.accept_7_3_5_1_1_72 52 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 51 124 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 51 124 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 50 124 253 (accept_3_3 50 124 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 49 124 253 (Polychromatic418967fa.accept_8_1_4_5_1_48 49 124 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 48 124 253
  (Polychromatic418967fa.accept_7_6_5_1_1_416 48 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 47 124 253 (accept_3_3 47 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  46 124 253 (Polychromatic418967fa.accept_7_4_5_1_1_418 46 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 45 124 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 45 124 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 44 124 253 (accept_3_3 44 124 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 43 124 253 (Polychromatic418967fa.accept_13_4_7_6_1_2359 43 124 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 42 124 253
  (Polychromatic418967fa.accept_9_6_7_1_1_145 42 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 41 124 253 (accept_3_3 41 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  40 124 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 40 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 39 124 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 39 124 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 38 124 253 (accept_3_3 38 124 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 37 124 253 (Polychromatic418967fa.accept_10_7_4_3_1_560 37 124 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 36 124 253
  (Polychromatic418967fa.accept_15_6_4_13_1_403 36 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 35 124 253 (accept_3_3 35 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  34 124 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 34 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 33 124 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 33 124 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 32 124 253 (accept_3_3 32 124 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 31 124 253 (Polychromatic418967fa.accept_7_3_5_1_1_72 31 124 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 30 124 253
  (Polychromatic418967fa.accept_9_3_7_1_1_143 30 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 29 124 253 (accept_3_3 29 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  28 124 253 (Polychromatic418967fa.accept_17_11_5_15_1_8144 28 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 27 124 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 27 124 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 26 124 253 (accept_3_3 26 124 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 25 124 253 (Polychromatic418967fa.accept_7_4_5_1_1_418 25 124 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 124 253
  (Polychromatic418967fa.accept_7_3_5_1_1_72 24 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 23 124 253 (accept_3_3 23 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  22 124 253 (Polychromatic418967fa.accept_9_4_7_1_1_379 22 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 21 124 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 21 124 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 20 124 253 (accept_3_3 20 124 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 19 124 253 (Polychromatic418967fa.accept_10_9_4_3_1_539 19 124 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 18 124 253
  (Polychromatic418967fa.accept_7_4_5_1_1_418 18 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 17 124 253 (accept_3_3 17 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  16 124 253 (Polychromatic418967fa.accept_19_16_10_6_1_11403 16 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 15 124 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 15 124 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 14 124 253 (accept_3_3 14 124 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 13 124 253 (Polychromatic418967fa.accept_7_6_5_1_1_416 13 124 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 12 124 253
  (Polychromatic418967fa.accept_9_3_7_1_1_143 12 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 11 124 253 (accept_3_3 11 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  10 124 253 (Polychromatic418967fa.accept_7_3_5_1_1_72 10 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 9 124 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 9 124 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 8 124 253 (accept_3_3 8 124 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 7 124 253 (Polychromatic418967fa.accept_10_7_4_3_1_560 7 124 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 6 124 253
  (Polychromatic418967fa.accept_7_6_5_1_1_416 6 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 5 124 253 (accept_3_3 5 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 4
  124 253 (Polychromatic418967fa.accept_7_4_5_1_1_418 4 124 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 3 124 253 (Polychromatic418967fa.accept_6_3_4_1_1_8 3 124 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 2 124 253 (accept_3_3 2 124 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 1 124 253 (Polychromatic418967fa.accept_8_1_4_5_1_48 1 124 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_one 124
  253))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (allB_succ 123 253 (allA_succ_of_accept 122 123 253 (accept_3_3 122 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 121 123 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 121 123 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 120 123 253 (Polychromatic418967fa.accept_9_3_6_1_1_24 120 123
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 119 123 253 (accept_3_3 119 123
  253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 118 123 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 118 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 117 123 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 117 123 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 116 123 253 (accept_3_3 116 123 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 115 123 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 115 123 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 114 123 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 114 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 113 123 253 (accept_3_3 113 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  112 123 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 112 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 111 123 253 (Polychromatic418967fa.accept_9_3_6_1_1_24 111 123 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 110 123 253 (accept_3_3 110 123 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 109 123 253 (Polychromatic418967fa.accept_19_14_9_6_1_8633 109
  123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 108 123 253
  (Polychromatic418967fa.accept_7_3_4_1_1_71 108 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 107 123 253 (accept_3_3 107 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  106 123 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 106 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 105 123 253 (Polychromatic418967fa.accept_12_9_3_1_1_303 105 123 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 104 123 253 (accept_3_3 104 123 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 103 123 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 103 123
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 102 123 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 102 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 101 123 253 (accept_3_3 101 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  100 123 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 100 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 99 123 253 (Polychromatic418967fa.accept_15_9_3_13_1_1686 99 123 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 98 123 253 (accept_3_3 98 123 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 97 123 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 97 123 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 96 123 253
  (Polychromatic418967fa.accept_7_5_4_1_1_412 96 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 95 123 253 (accept_3_3 95 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  94 123 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 94 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 93 123 253 (Polychromatic418967fa.accept_9_3_6_1_1_24 93 123 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 92 123 253 (accept_3_3 92 123 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 91 123 253 (Polychromatic418967fa.accept_15_1_3_13_1_2548 91 123 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 90 123 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 90 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 89 123 253 (accept_3_3 89 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  88 123 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 88 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 87 123 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 87 123 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 86 123 253 (accept_3_3 86 123 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 85 123 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 85 123 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 84 123 253
  (Polychromatic418967fa.accept_9_3_6_1_1_24 84 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 83 123 253 (accept_3_3 83 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  82 123 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 82 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 81 123 253 (Polychromatic418967fa.accept_12_9_3_1_1_303 81 123 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 80 123 253 (accept_3_3 80 123 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 79 123 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 79 123 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 78 123 253
  (Polychromatic418967fa.accept_4_2_3_1_1_2 78 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 77 123 253 (accept_3_3 77 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  76 123 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 76 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 75 123 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 75 123 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 74 123 253 (accept_3_3 74 123 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 73 123 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 73 123 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 72 123 253
  (Polychromatic418967fa.accept_15_12_3_13_1_4481 72 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 71 123 253 (accept_3_3 71 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 70 123 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 70 123 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 69 123 253 (Polychromatic418967fa.accept_12_9_3_1_1_303 69 123
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 68 123 253 (accept_3_3 68 123
  253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 67 123 253
  (Polychromatic418967fa.accept_9_4_6_1_1_393 67 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 66 123 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 66 123 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 65 123 253 (accept_3_3 65 123 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 64 123 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 64 123 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 63 123 253
  (Polychromatic418967fa.accept_22_19_13_11_1_12313 63 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 62 123 253 (accept_3_3 62 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 61 123 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 61 123 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 60 123 253 (Polychromatic418967fa.accept_14_4_11_1_1_940 60 123
  253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 59 123 253 (accept_3_3 59 123
  253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 58 123 253 (Polychromatic418967fa.accept_4_2_3_1_1_2
  58 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 57 123 253
  (Polychromatic418967fa.accept_9_3_6_1_1_24 57 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 56 123 253 (accept_3_3 56 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  55 123 253 (Polychromatic418967fa.accept_15_10_3_13_1_4480 55 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 54 123 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 54 123 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 53 123 253 (accept_3_3 53 123 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 52 123 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 52 123 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 51 123 253
  (Polychromatic418967fa.accept_19_13_9_6_1_4393 51 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 50 123 253 (accept_3_3 50 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  49 123 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 49 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 48 123 253 (Polychromatic418967fa.accept_9_3_6_1_1_24 48 123 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 47 123 253 (accept_3_3 47 123 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 46 123 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 46 123 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 45 123 253
  (Polychromatic418967fa.accept_7_3_4_1_1_71 45 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 44 123 253 (accept_3_3 44 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  43 123 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 43 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 42 123 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 42 123 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 41 123 253 (accept_3_3 41 123 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 40 123 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 40 123 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 39 123 253
  (Polychromatic418967fa.accept_9_3_6_1_1_24 39 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 38 123 253 (accept_3_3 38 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  37 123 253 (Polychromatic418967fa.accept_19_18_9_6_1_5815 37 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 36 123 253 (Polychromatic418967fa.accept_17_2_4_15_1_5451 36 123 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 35 123 253 (accept_3_3 35 123 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 34 123 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 34 123 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 33 123 253
  (Polychromatic418967fa.accept_7_5_4_1_1_412 33 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 32 123 253 (accept_3_3 32 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  31 123 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 31 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 30 123 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 30 123 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 29 123 253 (accept_3_3 29 123 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 28 123 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 28 123 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 27 123 253
  (Polychromatic418967fa.accept_15_12_3_13_1_4481 27 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 26 123 253 (accept_3_3 26 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 25 123 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 25 123 253 (Eq.refl Bool.true) (Eq.refl
  Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 24 123 253 (Polychromatic418967fa.accept_7_3_4_1_1_71 24 123 253
  (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 23 123 253 (accept_3_3 23 123 253
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 22 123 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 22
  123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 21 123 253
  (Polychromatic418967fa.accept_9_3_6_1_1_24 21 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 20 123 253 (accept_3_3 20 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  19 123 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 19 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 18 123 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 18 123 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 17 123 253 (accept_3_3 17 123 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 16 123 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 16 123 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 15 123 253
  (Polychromatic418967fa.accept_19_15_9_6_1_8667 15 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 14 123 253 (accept_3_3 14 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept
  13 123 253 (Polychromatic418967fa.accept_9_4_6_1_1_393 13 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 12 123 253 (Polychromatic418967fa.accept_7_5_4_1_1_412 12 123 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 11 123 253 (accept_3_3 11 123 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 10 123 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 10 123 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 9 123 253
  (Polychromatic418967fa.accept_12_9_3_1_1_303 9 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 8 123 253 (accept_3_3 8 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 7
  123 253 (Polychromatic418967fa.accept_9_7_6_1_1_709 7 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_succ_of_accept 6 123 253 (Polychromatic418967fa.accept_4_2_3_1_1_2 6 123 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 5 123 253 (accept_3_3 5 123 253 (Eq.refl Bool.true)
  (Eq.refl Bool.true)) (allA_succ_of_accept 4 123 253 (Polychromatic418967fa.accept_6_4_3_1_1_57 4 123 253 (Eq.refl
  Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 3 123 253
  (Polychromatic418967fa.accept_7_3_4_1_1_71 3 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl Bool.true))
  (allA_succ_of_accept 2 123 253 (accept_3_3 2 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true)) (allA_succ_of_accept 1
  123 253 (Polychromatic418967fa.accept_15_1_3_13_1_2548 1 123 253 (Eq.refl Bool.true) (Eq.refl Bool.true) (Eq.refl
  Bool.true)) (allA_one 123
  253)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (Polychromatic418967fa.branch_253_segment_000)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))


