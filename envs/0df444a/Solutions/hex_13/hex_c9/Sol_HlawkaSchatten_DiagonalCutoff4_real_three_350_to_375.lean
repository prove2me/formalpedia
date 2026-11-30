-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.real_three_350_to_375
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T22:26:30.471949+00:00
-- url     : https://prove2.me/submissions/c1be7c79-aeea-467c-9f2e-77d5907b77e1

import Theorems.hex_47.hex_8b.Thm_Hlawka350_band0
import Theorems.hex_aa.hex_15.Thm_Hlawka350_band1
import Theorems.hex_0b.hex_ff.Thm_Hlawka350_band2
import Theorems.hex_8c.hex_7a.Thm_Hlawka350_band3
import Theorems.hex_28.hex_69.Thm_Hlawka350_band4
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem solution :
    ∀ p : ℝ, (7/2:ℝ)≤p → p≤15/4 →
      HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by
  intro p hp hEnd
  by_cases split0 : p≤(71/20:ℝ)
  · exact Hlawka350.band0 p hp split0
  by_cases split1 : p≤(18/5:ℝ)
  · exact Hlawka350.band1 p (le_of_not_ge split0) split1
  by_cases split2 : p≤(73/20:ℝ)
  · exact Hlawka350.band2 p (le_of_not_ge split1) split2
  by_cases split3 : p≤(37/10:ℝ)
  · exact Hlawka350.band3 p (le_of_not_ge split2) split3
  exact Hlawka350.band4 p (le_of_not_ge split3) hEnd

#print axioms solution
