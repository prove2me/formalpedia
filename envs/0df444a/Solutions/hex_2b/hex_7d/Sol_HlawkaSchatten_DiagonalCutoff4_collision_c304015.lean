-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c304015
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T16:36:45.05647+00:00
-- url     : https://prove2.me/submissions/5fa23f42-f919-4957-afa1-0606ca420d3a

import Theorems.hex_43.hex_7b.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304015_s0
import Theorems.hex_97.hex_30.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304015_s1
import Theorems.hex_98.hex_e2.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304015_s2
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c304015 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![false, false, true], ![true, true, true]]) : False := by
  have h0 := collision_c304015_s0 p hpa hpb X hX
  have h1 := collision_c304015_s1 p hpa hpb X hX h0
  exact collision_c304015_s2 p hpa hpb X hX h1

theorem solution (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![false, false, true], ![true, true, true]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c304015 p hpa hpb X hX

#print axioms solution
