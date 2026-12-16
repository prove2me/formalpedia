-- Prove2me | Definitions.hex_04.hex_cd.Def_Sublemma_Defs_mo_261512
-- name    : Sublemma_Defs_mo_261512
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:19:29.648961+00:00
-- url     : https://prove2.me/theorems/04cd4119-d1d5-5dc7-a447-7b1b6e9ae9c8
-- title:
--   Definitions for A two-phase flux constraint on the unit interval
-- statement:
--   Supporting definitions for A two-phase flux constraint on the unit interval.
-- source:
--   https://mathoverflow.net/questions/261512

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Sublemma.Defs.mo_261512
open MeasureTheory Set
open scoped Classical

namespace Problem

noncomputable def cell : Measure ℝ := volume.restrict (Ico 0 1)

end Problem

open Problem
end Sublemma.Defs.mo_261512


