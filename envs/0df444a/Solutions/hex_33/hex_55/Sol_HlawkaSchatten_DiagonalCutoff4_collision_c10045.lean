-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c10045
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T12:17:20.599844+00:00
-- url     : https://prove2.me/submissions/1283a1d3-b75d-46b4-972b-33c4caaaa700

import Theorems.hex_9d.hex_90.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10045_s0
import Theorems.hex_0e.hex_86.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10045_s1
import Theorems.hex_d2.hex_6c.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10045_s2
import Theorems.hex_59.hex_15.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10045_s3
import Theorems.hex_44.hex_6e.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10045_s4
import Theorems.hex_e4.hex_48.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10045_s5
import Theorems.hex_10.hex_56.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10045_s6
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c10045 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, false, true]]) : False := by
  have h0 := collision_c10045_s0 p hpa hpb X hX
  have h1 := collision_c10045_s1 p hpa hpb X hX h0
  have h2 := collision_c10045_s2 p hpa hpb X hX h1
  have h3 := collision_c10045_s3 p hpa hpb X hX h2
  have h4 := collision_c10045_s4 p hpa hpb X hX h3
  have h5 := collision_c10045_s5 p hpa hpb X hX h4
  exact collision_c10045_s6 p hpa hpb X hX h5

theorem solution (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, false, true]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c10045 p hpa hpb X hX

#print axioms solution
