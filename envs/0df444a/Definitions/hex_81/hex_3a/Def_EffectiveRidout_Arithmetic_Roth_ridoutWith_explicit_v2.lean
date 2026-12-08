-- Prove2me | Definitions.hex_81.hex_3a.Def_EffectiveRidout_Arithmetic_Roth_ridoutWith_explicit_v2
-- name    : EffectiveRidout_Arithmetic_Roth_ridoutWith_explicit_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:44:56.870512+00:00
-- url     : https://prove2.me/theorems/813a8024-344d-5126-bd72-52c9e0f11f56
-- title:
--   Ridout bound with explicit constant
-- statement:
--   The Ridout bound with constants taken from the explicit constant function.
-- source:
--   alpo.ge/statements_only, EffectiveRidout.lean:46

import Mathlib
import Definitions.hex_09.hex_34.Def_EffectiveRidout_Arithmetic_Roth_RidoutWith_v2
import Definitions.hex_4e.hex_a6.Def_EffectiveRidout_Arithmetic_Roth_ridoutExplicit_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace EffectiveRidout
namespace Arithmetic.Roth

def ridoutWith_explicit : Prop := RidoutWith ridoutExplicit


