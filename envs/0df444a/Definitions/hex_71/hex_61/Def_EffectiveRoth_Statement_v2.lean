-- Prove2me | Definitions.hex_71.hex_61.Def_EffectiveRoth_Statement_v2
-- name    : EffectiveRoth_Statement_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:13.745503+00:00
-- url     : https://prove2.me/theorems/71610a22-3609-5af9-8c42-71ed2e566ff9
-- title:
--   Effective Roth, statement
-- statement:
--   The effective Roth statement, which asserts the explicit threshold bound.
-- source:
--   alpo.ge/statements_only, EffectiveRoth.lean:24

import Mathlib
import Definitions.hex_15.hex_99.Def_EffectiveRoth_ExplicitBounds_RothTheorem_rpow_lt_abs_sub_of_rothExplicitThreshold_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace EffectiveRoth

def Statement : Prop :=
  ExplicitBounds.RothTheorem.rpow_lt_abs_sub_of_rothExplicitThreshold


