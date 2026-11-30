-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c303060
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T15:57:03.767999+00:00
-- url     : https://prove2.me/submissions/71cc512d-e9f3-4e99-adde-1f514aed5d65

import Theorems.hex_61.hex_55.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c303060_s0
import Theorems.hex_b1.hex_ac.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c303060_s1
import Theorems.hex_47.hex_0c.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c303060_s2
import Theorems.hex_d1.hex_60.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c303060_s3
import Theorems.hex_85.hex_95.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c303060_s4
import Theorems.hex_18.hex_8f.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c303060_s5
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c303060 (p : ℝ) (hpa : (131/32 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (7521/5000 : ℝ) (91389/50000 : ℝ) (76461/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, false]]) : False := by
  have h0 := collision_c303060_s0 p hpa hpb X hX
  have h1 := collision_c303060_s1 p hpa hpb X hX h0
  have h2 := collision_c303060_s2 p hpa hpb X hX h1
  have h3 := collision_c303060_s3 p hpa hpb X hX h2
  have h4 := collision_c303060_s4 p hpa hpb X hX h3
  exact collision_c303060_s5 p hpa hpb X hX h4

theorem solution (p : ℝ) (hpa : (131/32 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (7521/5000 : ℝ) (91389/50000 : ℝ) (76461/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, false]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c303060 p hpa hpb X hX

#print axioms solution
