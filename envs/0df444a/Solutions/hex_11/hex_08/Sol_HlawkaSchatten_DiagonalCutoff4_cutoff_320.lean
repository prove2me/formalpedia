-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.cutoff_320
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T09:18:01.888676+00:00
-- url     : https://prove2.me/submissions/55dff6c8-4601-4fc7-8636-a6b65aef99b0

import Theorems.hex_3f.hex_b0.Thm_HlawkaSchatten_DiagonalCutoff4_cutoff_330
import Theorems.hex_f0.hex_53.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_320_to_330
import Theorems.hex_6f.hex_78.Thm_HlawkaSchatten_DiagonalCutoff21_complex_least_of_real_three
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem solution :
    ∀ p : ℝ, (16/5:ℝ)≤p →
      IsLeast {C : ℝ | ∀ n : ℕ,
        HasHlawkaConstant (lpNorm p : (Fin n → ℂ) → ℝ) C} (cyclicConstant p) := by
  intro p hp
  by_cases hUpper : (33/10:ℝ)≤p
  · exact HlawkaSchatten.DiagonalCutoff4.cutoff_330 p hUpper
  · apply HlawkaSchatten.DiagonalCutoff21.complex_least_of_real_three p ((by norm_num : (1:ℝ)<16/5).trans_le hp)
    exact HlawkaSchatten.DiagonalCutoff4.real_three_320_to_330 p hp (le_of_not_ge hUpper)

#print axioms solution
