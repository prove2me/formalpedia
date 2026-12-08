-- Prove2me | Definitions.hex_90.hex_56.Def_ClassGroupsAndFields_Statement
-- name    : ClassGroupsAndFields_Statement
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:51:22.325627+00:00
-- url     : https://prove2.me/theorems/9056ef71-6d6b-5c65-8771-c18537785741
-- title:
--   Class groups and fields statement
-- statement:
--   The combined claim that the counting bounds hold with the five-exponential constant and with the six-exponential constant.
-- source:
--   alpo.ge/statements_only, ClassGroupsAndFields.lean:137

import Mathlib
import Definitions.hex_bb.hex_91.Def_ClassGroupsAndFields_ExplicitBounds_CountingFieldsBounds_TowerConstants_CountsFiveExponentials
import Definitions.hex_ec.hex_72.Def_ClassGroupsAndFields_ExplicitBounds_CountingFieldsBounds_TowerConstants_countsSixExponentials

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace ClassGroupsAndFields

def Statement : Prop :=
  ExplicitBounds.CountingFieldsBounds.TowerConstants.CountsFiveExponentials ∧ ExplicitBounds.CountingFieldsBounds.TowerConstants.countsSixExponentials


