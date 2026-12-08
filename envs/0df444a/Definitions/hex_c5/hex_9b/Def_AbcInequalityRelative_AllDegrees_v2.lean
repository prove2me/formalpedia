-- Prove2me | Definitions.hex_c5.hex_9b.Def_AbcInequalityRelative_AllDegrees_v2
-- name    : AbcInequalityRelative_AllDegrees_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:11.278989+00:00
-- url     : https://prove2.me/theorems/c59b0f16-6a9a-54cc-bdf2-6671a8ff6fad
-- title:
--   Abc inequality in all degrees
-- statement:
--   Conjunction of the explicit slope two and slope one inequalities over all number fields.
-- source:
--   alpo.ge/statements_only, AbcInequalityRelative.lean:64

import Mathlib
import Definitions.hex_b3.hex_b2.Def_AbcInequalityRelative_Arithmetic_ConstantSlope_SlopeOneExplicit_v2
import Definitions.hex_b2.hex_cf.Def_AbcInequalityRelative_Arithmetic_ConstantSlope_SlopeTwoExplicit_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AbcInequalityRelative

def AllDegrees : Prop :=
  Arithmetic.ConstantSlope.SlopeTwoExplicit ∧ Arithmetic.ConstantSlope.SlopeOneExplicit


