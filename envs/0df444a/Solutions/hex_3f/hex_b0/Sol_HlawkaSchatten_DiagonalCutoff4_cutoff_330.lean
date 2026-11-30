-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.cutoff_330
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:42:17.803492+00:00
-- url     : https://prove2.me/submissions/599fcbee-2cd1-43e8-b6bc-ea0f60ffa0a5

import Theorems.hex_ea.hex_9a.Thm_HlawkaSchatten_DiagonalCutoff4_cutoff_350
import Theorems.hex_d3.hex_ac.Thm_HlawkaSchatten_DiagonalCutoff4_real_three_330_to_350
import Theorems.hex_6f.hex_78.Thm_HlawkaSchatten_DiagonalCutoff21_complex_least_of_real_three
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem solution :
    ∀ p : ℝ, (33/10:ℝ)≤p →
      IsLeast {C : ℝ | ∀ n : ℕ,
        HasHlawkaConstant (lpNorm p : (Fin n → ℂ) → ℝ) C} (cyclicConstant p) := by
  intro p hp
  by_cases hUpper : (7/2:ℝ)≤p
  · exact HlawkaSchatten.DiagonalCutoff4.cutoff_350 p hUpper
  · apply HlawkaSchatten.DiagonalCutoff21.complex_least_of_real_three p ((by norm_num : (1:ℝ)<33/10).trans_le hp)
    exact HlawkaSchatten.DiagonalCutoff4.real_three_330_to_350 p hp (le_of_not_ge hUpper)

#print axioms solution
