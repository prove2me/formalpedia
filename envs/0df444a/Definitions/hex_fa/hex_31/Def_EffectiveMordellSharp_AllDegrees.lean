-- Prove2me | Definitions.hex_fa.hex_31.Def_EffectiveMordellSharp_AllDegrees
-- name    : EffectiveMordellSharp_AllDegrees
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:53.655922+00:00
-- url     : https://prove2.me/theorems/fa31fc1e-afc6-552f-81ee-fc5528cd8fa8
-- title:
--   All-degrees effective Mordell and Siegel
-- statement:
--   The conjunction of the Mordell bound and the Siegel bound for plane curves of all degrees.
-- source:
--   alpo.ge/statements_only, EffectiveMordellSharp.lean:118

import Mathlib
import Definitions.hex_ec.hex_d6.Def_EffectiveMordellSharp_Arithmetic_IntegralPoints_AllDegrees_Mordell_v2
import Definitions.hex_91.hex_8a.Def_EffectiveMordellSharp_Arithmetic_IntegralPoints_AllDegrees_Siegel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace EffectiveMordellSharp

def AllDegrees : Prop :=
  Arithmetic.IntegralPoints.AllDegrees.Mordell ∧ Arithmetic.IntegralPoints.AllDegrees.Siegel


