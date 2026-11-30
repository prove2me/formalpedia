-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff16.real_three_window11
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-26T01:07:34.608911+00:00
-- url     : https://prove2.me/submissions/c5b7fa1c-4361-40b0-8ee3-a04f27a1c66d

import Theorems.hex_13.hex_33.Thm_HlawkaSchatten_DiagonalCutoff16_real_three_w011_s000_001
import Theorems.hex_d2.hex_e8.Thm_HlawkaSchatten_DiagonalCutoff16_real_three_w011_s002_003
import Theorems.hex_f0.hex_cd.Thm_HlawkaSchatten_DiagonalCutoff16_real_three_w011_s004_005
import Theorems.hex_11.hex_28.Thm_HlawkaSchatten_DiagonalCutoff16_real_three_w011_s006_007
import Theorems.hex_6a.hex_70.Thm_HlawkaSchatten_DiagonalCutoff16_real_three_w011_s008_009
import Theorems.hex_4d.hex_8a.Thm_HlawkaSchatten_DiagonalCutoff16_real_three_w011_s010_011
import Theorems.hex_f1.hex_50.Thm_HlawkaSchatten_DiagonalCutoff16_real_three_w011_s012_013
import Theorems.hex_d6.hex_5f.Thm_HlawkaSchatten_DiagonalCutoff16_real_three_w011_s014_015
import Theorems.hex_c8.hex_42.Thm_HlawkaSchatten_DiagonalCutoff16_real_three_w011_s016_017
import Theorems.hex_7c.hex_4b.Thm_HlawkaSchatten_DiagonalCutoff16_real_three_w011_s018_019
import Theorems.hex_8d.hex_00.Thm_HlawkaSchatten_DiagonalCutoff16_real_three_w011_s020_021
import Theorems.hex_66.hex_ff.Thm_HlawkaSchatten_DiagonalCutoff16_real_three_w011_s022_023
import Theorems.hex_58.hex_14.Thm_HlawkaSchatten_DiagonalCutoff16_real_three_w011_s024_025
import Theorems.hex_99.hex_e6.Thm_HlawkaSchatten_DiagonalCutoff16_real_three_w011_s026_027
import Theorems.hex_08.hex_fb.Thm_HlawkaSchatten_DiagonalCutoff16_real_three_w011_s028_029
import Theorems.hex_15.hex_83.Thm_HlawkaSchatten_DiagonalCutoff16_real_three_w011_s030_031
import Mathlib.Tactic.Linarith
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
theorem solution :
    ∀ p : ℝ, (263/16 : ℝ) ≤ p → p ≤ (33/2 : ℝ) →
      HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by

  intro p hpa hpb
  by_cases h0 : p ≤ (4209/256 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff16.real_three_w011_s000_001 p (by linarith) h0
  by_cases h1 : p ≤ (2105/128 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff16.real_three_w011_s002_003 p (by linarith) h1
  by_cases h2 : p ≤ (4211/256 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff16.real_three_w011_s004_005 p (by linarith) h2
  by_cases h3 : p ≤ (1053/64 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff16.real_three_w011_s006_007 p (by linarith) h3
  by_cases h4 : p ≤ (4213/256 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff16.real_three_w011_s008_009 p (by linarith) h4
  by_cases h5 : p ≤ (2107/128 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff16.real_three_w011_s010_011 p (by linarith) h5
  by_cases h6 : p ≤ (4215/256 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff16.real_three_w011_s012_013 p (by linarith) h6
  by_cases h7 : p ≤ (527/32 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff16.real_three_w011_s014_015 p (by linarith) h7
  by_cases h8 : p ≤ (4217/256 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff16.real_three_w011_s016_017 p (by linarith) h8
  by_cases h9 : p ≤ (2109/128 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff16.real_three_w011_s018_019 p (by linarith) h9
  by_cases h10 : p ≤ (4219/256 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff16.real_three_w011_s020_021 p (by linarith) h10
  by_cases h11 : p ≤ (1055/64 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff16.real_three_w011_s022_023 p (by linarith) h11
  by_cases h12 : p ≤ (4221/256 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff16.real_three_w011_s024_025 p (by linarith) h12
  by_cases h13 : p ≤ (2111/128 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff16.real_three_w011_s026_027 p (by linarith) h13
  by_cases h14 : p ≤ (4223/256 : ℝ)
  · exact HlawkaSchatten.DiagonalCutoff16.real_three_w011_s028_029 p (by linarith) h14
  exact HlawkaSchatten.DiagonalCutoff16.real_three_w011_s030_031 p (by linarith) hpb
#print axioms solution
