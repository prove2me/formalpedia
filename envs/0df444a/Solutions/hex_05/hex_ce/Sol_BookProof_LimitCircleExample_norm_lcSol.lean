-- Prove2me | solution 1 for BookProof.LimitCircleExample.norm_lcSol
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-21T12:15:09.053983+00:00
-- url     : https://prove2.me/submissions/9ebea383-92df-4bc3-b77c-27b0aba3ec68

-- Generated from ChapterLimitCircleExample.lean — solution of BookProof.LimitCircleExample.norm_lcSol
import Mathlib
import Definitions.hex_b6.hex_c7.Def_ChapterLimitCircleExample
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_5e.hex_79.Def_ChapterScalaronWallEsa
import Definitions.hex_6e.hex_9f.Def_ChapterWallDeficiencyObstruction
open BookProof.LimitCircleExample




open MeasureTheory Real
open BookProof.FarisLavine BookProof.ScalaronEsa BookProof.ScalaronWallEsa
open BookProof.WallDeficiencyObstruction

noncomputable section

set_option maxHeartbeats 1000000 in
theorem solution (x : ℝ) : ‖lcSol x‖ = Real.exp (lcP x) := by

  rw [lcSol, Complex.norm_exp]
  congr 1
  simp
