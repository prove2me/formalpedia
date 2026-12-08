-- Prove2me | Definitions.hex_f6.hex_90.Def_EffectiveFaltingsCosets_Statement
-- name    : EffectiveFaltingsCosets_Statement
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:05:47.810271+00:00
-- url     : https://prove2.me/theorems/f690b7d3-d45f-5f6e-b319-0c6f36a43c5e
-- title:
--   Effective Faltings cosets statement
-- statement:
--   The combined claim of an explicit bound with the Vojta constant, Ackermann bounds, and the cut out statement.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:428

import Mathlib
import Definitions.hex_13.hex_81.Def_EffectiveFaltingsCosets_AckermannBounds
import Definitions.hex_44.hex_01.Def_EffectiveFaltingsCosets_Arithmetic_VojtaEffective_vojtaConst
import Definitions.hex_f7.hex_61.Def_EffectiveFaltingsCosets_CutOutInWeight
import Definitions.hex_36.hex_74.Def_EffectiveFaltingsCosets_ExplicitWith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltingsCosets

def Statement : Prop :=
  ExplicitWith Arithmetic.VojtaEffective.vojtaConst ∧ AckermannBounds ∧ CutOutInWeight


