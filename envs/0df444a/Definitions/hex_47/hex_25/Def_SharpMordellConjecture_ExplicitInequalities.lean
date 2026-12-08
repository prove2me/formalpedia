-- Prove2me | Definitions.hex_47.hex_25.Def_SharpMordellConjecture_ExplicitInequalities
-- name    : SharpMordellConjecture_ExplicitInequalities
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:08:05.725299+00:00
-- url     : https://prove2.me/theorems/47255766-537e-5a25-ac0a-a987f3465b37
-- title:
--   Explicit inequalities
-- statement:
--   A conjunction of explicit sharp Mordell inequalities whose constants use the Ackermann function.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:748

import Mathlib
import Definitions.hex_4c.hex_64.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_SharpMordellAllWith
import Definitions.hex_e9.hex_17.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_SharpMordellExplicit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture

def ExplicitInequalities : Prop :=
  (Arithmetic.SmoothCurve.SharpMordellExplicit fun s => ack 19 (s + 5)) ∧
    Arithmetic.SmoothCurve.SharpMordellAllWith fun s => ack 19 (s + 5)


