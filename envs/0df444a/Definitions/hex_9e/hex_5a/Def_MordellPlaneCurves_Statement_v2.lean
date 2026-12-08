-- Prove2me | Definitions.hex_9e.hex_5a.Def_MordellPlaneCurves_Statement_v2
-- name    : MordellPlaneCurves_Statement_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:49:06.000133+00:00
-- url     : https://prove2.me/theorems/9e5a0751-5b0a-55d2-a91e-971c6644b7c7
-- title:
--   Mordell plane curves package
-- statement:
--   The statement consisting only of the explicit height bound for points on plane curves.
-- source:
--   alpo.ge/statements_only, MordellPlaneCurves.lean:67

import Mathlib
import Definitions.hex_22.hex_98.Def_MordellPlaneCurves_ExplicitBounds_CurveHeights_mordell_height_max_le_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace MordellPlaneCurves

def Statement : Prop :=
  ExplicitBounds.CurveHeights.mordell_height_max_le


