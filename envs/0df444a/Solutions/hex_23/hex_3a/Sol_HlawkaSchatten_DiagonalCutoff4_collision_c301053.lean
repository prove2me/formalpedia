-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c301053
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T14:31:32.506298+00:00
-- url     : https://prove2.me/submissions/c39e14a1-be68-4779-9a36-7e61d8267c36

import Theorems.hex_60.hex_a8.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301053_s0
import Theorems.hex_e9.hex_d0.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301053_s1
import Theorems.hex_56.hex_a9.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301053_s2
import Theorems.hex_da.hex_cf.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301053_s3
import Theorems.hex_3e.hex_a8.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301053_s4
import Theorems.hex_bd.hex_69.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301053_s5
import Theorems.hex_8a.hex_15.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301053_s6
import Theorems.hex_ff.hex_a3.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301053_s7
import Theorems.hex_2b.hex_98.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301053_s8
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem solution (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (36981/25000 : ℝ) (92391/50000 : ℝ) (4759/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, false, true]]) : False := by
  have h0 := collision_c301053_s0 p hpa hpb X hX
  have h1 := collision_c301053_s1 p hpa hpb X hX h0
  have h2 := collision_c301053_s2 p hpa hpb X hX h1
  have h3 := collision_c301053_s3 p hpa hpb X hX h2
  have h4 := collision_c301053_s4 p hpa hpb X hX h3
  have h5 := collision_c301053_s5 p hpa hpb X hX h4
  have h6 := collision_c301053_s6 p hpa hpb X hX h5
  have h7 := collision_c301053_s7 p hpa hpb X hX h6
  exact collision_c301053_s8 p hpa hpb X hX h7
