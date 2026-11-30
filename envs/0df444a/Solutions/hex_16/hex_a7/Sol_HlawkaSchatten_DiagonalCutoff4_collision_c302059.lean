-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c302059
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T15:22:54.321984+00:00
-- url     : https://prove2.me/submissions/db77eaed-b475-4e41-a982-2043714b47ea

import Theorems.hex_7b.hex_90.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302059_s0
import Theorems.hex_b6.hex_dd.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302059_s1
import Theorems.hex_49.hex_87.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302059_s2
import Theorems.hex_80.hex_17.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302059_s3
import Theorems.hex_16.hex_0d.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302059_s4
import Theorems.hex_e5.hex_e8.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302059_s5
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c302059 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (131/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (14917/10000 : ℝ) (36753/20000 : ℝ) (4769/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![false, true, true]]) : False := by
  have h0 := collision_c302059_s0 p hpa hpb X hX
  have h1 := collision_c302059_s1 p hpa hpb X hX h0
  have h2 := collision_c302059_s2 p hpa hpb X hX h1
  have h3 := collision_c302059_s3 p hpa hpb X hX h2
  have h4 := collision_c302059_s4 p hpa hpb X hX h3
  exact collision_c302059_s5 p hpa hpb X hX h4

theorem solution (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (131/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (14917/10000 : ℝ) (36753/20000 : ℝ) (4769/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![false, true, true]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c302059 p hpa hpb X hX

#print axioms solution
