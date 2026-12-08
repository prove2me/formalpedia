-- Prove2me | Definitions.hex_38.hex_49.Def_EffectiveMordellSharp_Statement
-- name    : EffectiveMordellSharp_Statement
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:51:35.00118+00:00
-- url     : https://prove2.me/theorems/38498819-263a-5a75-af0d-8aa906938b9e
-- title:
--   Effective Mordell, sharp form
-- statement:
--   The combined statement: the special-case bounds together with the all-degrees Mordell and Siegel bounds.
-- source:
--   alpo.ge/statements_only, EffectiveMordellSharp.lean:121

import Mathlib
import Definitions.hex_fa.hex_31.Def_EffectiveMordellSharp_AllDegrees
import Definitions.hex_31.hex_c0.Def_EffectiveMordellSharp_Special

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace EffectiveMordellSharp

def Statement : Prop :=
  Special ∧ AllDegrees


