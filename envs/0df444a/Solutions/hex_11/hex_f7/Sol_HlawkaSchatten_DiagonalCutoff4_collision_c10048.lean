-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c10048
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T12:18:22.881822+00:00
-- url     : https://prove2.me/submissions/95d0dda0-7eea-4dbe-8566-eadd8d2f52fb

import Theorems.hex_ea.hex_07.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10048_s0
import Theorems.hex_73.hex_ea.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10048_s1
import Theorems.hex_78.hex_1f.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10048_s2
import Theorems.hex_aa.hex_f1.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10048_s3
import Theorems.hex_36.hex_98.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10048_s4
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c10048 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![false, false, false]]) : False := by
  have h0 := collision_c10048_s0 p hpa hpb X hX
  have h1 := collision_c10048_s1 p hpa hpb X hX h0
  have h2 := collision_c10048_s2 p hpa hpb X hX h1
  have h3 := collision_c10048_s3 p hpa hpb X hX h2
  exact collision_c10048_s4 p hpa hpb X hX h3

theorem solution (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![false, false, false]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c10048 p hpa hpb X hX

#print axioms solution
