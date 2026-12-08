-- Prove2me | Definitions.hex_b8.hex_4d.Def_AbcInequalityRelative_RelativeForm_v2
-- name    : AbcInequalityRelative_RelativeForm_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:08.130105+00:00
-- url     : https://prove2.me/theorems/b84dd9d2-35ea-55e4-8576-234687513ba9
-- title:
--   Relative form of the abc inequality
-- statement:
--   The relative fixed degree abc inequality.
-- source:
--   alpo.ge/statements_only, AbcInequalityRelative.lean:61

import Mathlib
import Definitions.hex_09.hex_0a.Def_AbcInequalityRelative_Arithmetic_FixedDegree_AbcRelativeFixedDegree_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AbcInequalityRelative

def RelativeForm : Prop :=
  Arithmetic.FixedDegree.AbcRelativeFixedDegree


