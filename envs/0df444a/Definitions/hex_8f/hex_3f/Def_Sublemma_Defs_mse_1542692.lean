-- Prove2me | Definitions.hex_8f.hex_3f.Def_Sublemma_Defs_mse_1542692
-- name    : Sublemma_Defs_mse_1542692
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:19:29.689321+00:00
-- url     : https://prove2.me/theorems/8f3f4437-da89-5424-9270-10de68e16436
-- title:
--   Definitions for Telescoping areas with total one
-- statement:
--   Supporting definitions for Telescoping areas with total one.
-- source:
--   https://math.stackexchange.com/questions/1542692

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Sublemma.Defs.mse_1542692
namespace Problem

noncomputable def area (i : ℕ) : ℝ := (1/((i:ℝ)+1))*(1/((i:ℝ)+2))

end Problem

open Problem
end Sublemma.Defs.mse_1542692


