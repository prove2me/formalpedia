-- Prove2me | Definitions.hex_11.hex_08.Def_EffectiveMordell_Statement
-- name    : EffectiveMordell_Statement
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:57:20.654599+00:00
-- url     : https://prove2.me/theorems/11081127-db60-5f79-a760-8aad321ae064
-- title:
--   Effective Mordell statement
-- statement:
--   The combined claim of the plane height bound and the plane genus equivalence.
-- source:
--   alpo.ge/statements_only, EffectiveMordell.lean:106

import Mathlib
import Definitions.hex_9d.hex_df.Def_EffectiveMordell_Arithmetic_CurveHeights_Plane_v2
import Definitions.hex_c8.hex_02.Def_EffectiveMordell_Arithmetic_SmoothCurve_PlaneGenus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveMordell

def Statement : Prop :=
  Arithmetic.CurveHeights.Plane ∧ Arithmetic.SmoothCurve.PlaneGenus


