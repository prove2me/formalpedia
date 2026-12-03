-- Prove2me | solution 1 for KarimiPL.Rel.esc_of_sc
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:10:03.709469+00:00
-- url     : https://prove2.me/submissions/5b6c0d6b-0b0f-44a5-9062-d36645e1daf6

import Mathlib
import Definitions.hex_e2.hex_77.Def_ShiOptrates_FunctionClass
import Definitions.hex_95.hex_4b.Def_KarimiPL_Rel_Conditions

open KarimiPL.Rel

theorem solution {d : ℕ} (f : E d → ℝ) (p : E d → E d) (hp : IsProjSel f p)
    (μ : ℝ) (hμ : 0 < μ) (hSC : SC f μ) :
    ESC f p μ := by
  intro x y hxy
  exact hSC x y
