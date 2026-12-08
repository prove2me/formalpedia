-- Prove2me | Definitions.hex_d8.hex_03.Def_AbcInequalityRelative_Statement_v2
-- name    : AbcInequalityRelative_Statement_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:12.196025+00:00
-- url     : https://prove2.me/theorems/d803474f-5ec5-5a5f-838d-bd82f7af2805
-- title:
--   Abc inequality with relative bounds (statement)
-- statement:
--   The conjunction of the relative form and the all degrees form of the abc inequality.
-- source:
--   alpo.ge/statements_only, AbcInequalityRelative.lean:67

import Mathlib
import Definitions.hex_c5.hex_9b.Def_AbcInequalityRelative_AllDegrees_v2
import Definitions.hex_b8.hex_4d.Def_AbcInequalityRelative_RelativeForm_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AbcInequalityRelative

def Statement : Prop :=
  RelativeForm ∧ AllDegrees


