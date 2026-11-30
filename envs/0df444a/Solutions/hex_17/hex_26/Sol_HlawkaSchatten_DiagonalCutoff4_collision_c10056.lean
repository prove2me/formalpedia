-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c10056
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T12:23:59.323172+00:00
-- url     : https://prove2.me/submissions/90b2d74e-76b8-4c8d-91b7-8a1dd40cb40c

import Theorems.hex_b0.hex_01.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10056_s0
import Theorems.hex_d3.hex_9f.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10056_s1
import Theorems.hex_2d.hex_c6.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10056_s2
import Theorems.hex_08.hex_68.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10056_s3
import Theorems.hex_fc.hex_90.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10056_s4
import Theorems.hex_1a.hex_43.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10056_s5
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c10056 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![false, false, false]]) : False := by
  have h0 := collision_c10056_s0 p hpa hpb X hX
  have h1 := collision_c10056_s1 p hpa hpb X hX h0
  have h2 := collision_c10056_s2 p hpa hpb X hX h1
  have h3 := collision_c10056_s3 p hpa hpb X hX h2
  have h4 := collision_c10056_s4 p hpa hpb X hX h3
  exact collision_c10056_s5 p hpa hpb X hX h4

theorem solution (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![false, false, false]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c10056 p hpa hpb X hX

#print axioms solution
