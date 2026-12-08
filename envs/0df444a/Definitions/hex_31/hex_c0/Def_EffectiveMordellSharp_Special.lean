-- Prove2me | Definitions.hex_31.hex_c0.Def_EffectiveMordellSharp_Special
-- name    : EffectiveMordellSharp_Special
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:31.917087+00:00
-- url     : https://prove2.me/theorems/31c01cae-db2e-58fb-8c44-071a37f68146
-- title:
--   Special cases of effective Mordell
-- statement:
--   The conjunction of the smooth plane curve bound and the superelliptic bound.
-- source:
--   alpo.ge/statements_only, EffectiveMordellSharp.lean:115

import Mathlib
import Definitions.hex_b4.hex_53.Def_EffectiveMordellSharp_Arithmetic_CurveHeights_SmoothPlane

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace EffectiveMordellSharp

def Special : Prop :=
  Arithmetic.CurveHeights.SmoothPlane ∧ Arithmetic.CurveHeights.Superelliptic


