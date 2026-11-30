-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.collision_c10060
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T12:28:03.913503+00:00
-- url     : https://prove2.me/submissions/b3e48ae4-e4c0-4b82-9bdc-fb16646a16f6

import Theorems.hex_b3.hex_45.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10060_s0
import Theorems.hex_84.hex_17.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10060_s1
import Theorems.hex_b6.hex_33.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10060_s2
import Theorems.hex_92.hex_01.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10060_s3
import Theorems.hex_77.hex_e6.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10060_s4
import Theorems.hex_59.hex_3f.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10060_s5
import Theorems.hex_ed.hex_b6.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10060_s6
import Theorems.hex_56.hex_56.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10060_s7
import Theorems.hex_04.hex_a5.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10060_s8
import Theorems.hex_f7.hex_6c.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10060_s9
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4
theorem HlawkaSchatten.DiagonalCutoff4.collision_c10060 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (129/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, false]]) : False := by
  have h0 := collision_c10060_s0 p hpa hpb X hX
  have h1 := collision_c10060_s1 p hpa hpb X hX h0
  have h2 := collision_c10060_s2 p hpa hpb X hX h1
  have h3 := collision_c10060_s3 p hpa hpb X hX h2
  have h4 := collision_c10060_s4 p hpa hpb X hX h3
  have h5 := collision_c10060_s5 p hpa hpb X hX h4
  have h6 := collision_c10060_s6 p hpa hpb X hX h5
  have h7 := collision_c10060_s7 p hpa hpb X hX h6
  have h8 := collision_c10060_s8 p hpa hpb X hX h7
  exact collision_c10060_s9 p hpa hpb X hX h8

theorem solution (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (129/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, false]]) : False := by
  exact HlawkaSchatten.DiagonalCutoff4.collision_c10060 p hpa hpb X hX

#print axioms solution
