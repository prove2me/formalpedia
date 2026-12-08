-- Prove2me | Definitions.hex_de.hex_02.Def_EffectiveRidout_Statement_v2
-- name    : EffectiveRidout_Statement_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:54.30756+00:00
-- url     : https://prove2.me/theorems/de02b360-b87a-5f98-be54-6b70723da5fb
-- title:
--   Effective Ridout statement
-- statement:
--   The statement that the Ridout bound holds with the explicit constant.
-- source:
--   alpo.ge/statements_only, EffectiveRidout.lean:50

import Mathlib
import Definitions.hex_81.hex_3a.Def_EffectiveRidout_Arithmetic_Roth_ridoutWith_explicit_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace EffectiveRidout

def Statement : Prop :=
  Arithmetic.Roth.ridoutWith_explicit


