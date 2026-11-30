-- Prove2me | solution 1 for HlawkaSchatten.DiagonalBelow16.real_three_w001_s000_001
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-27T00:42:32.877882+00:00
-- url     : https://prove2.me/submissions/1b89a0a6-72bc-4123-8190-a78626bbf83f

import Theorems.hex_50.hex_a7.Thm_HlawkaSchatten_DiagonalBelow16_real_three_w001_s000_000
import Theorems.hex_c3.hex_14.Thm_HlawkaSchatten_DiagonalBelow16_real_three_w001_s001_001
import Mathlib.Tactic.Linarith
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem solution :
    ∀ p : ℝ, (1021/64 : ℝ) ≤ p → p ≤ (4085/256 : ℝ) →
      HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by
  intro p hp hq
  by_cases h : p ≤ (8169/512 : ℝ)
  · exact HlawkaSchatten.DiagonalBelow16.real_three_w001_s000_000 p (by linarith) h
  exact HlawkaSchatten.DiagonalBelow16.real_three_w001_s001_001 p (by linarith) hq

#print axioms solution
