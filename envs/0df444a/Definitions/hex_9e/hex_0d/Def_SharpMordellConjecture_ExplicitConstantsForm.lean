-- Prove2me | Definitions.hex_9e.hex_0d.Def_SharpMordellConjecture_ExplicitConstantsForm
-- name    : SharpMordellConjecture_ExplicitConstantsForm
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:08:37.610932+00:00
-- url     : https://prove2.me/theorems/9e0de575-7626-582d-8193-6c0b1cff41d9
-- title:
--   Explicit constants form
-- statement:
--   A conjunction of the discriminant height being a height of $\psi$, a sharp Mordell bound for it, Weil heights bounded by discriminants, and leastness.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:762

import Mathlib
import Definitions.hex_c5.hex_6f.Def_SharpMordellConjecture_Arithmetic_MilnorWood_nestedBound
import Definitions.hex_97.hex_00.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_DiscIsPsi
import Definitions.hex_3d.hex_8c.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_DiscsOfWeil
import Definitions.hex_9b.hex_0d.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_SharpMordellDisc
import Definitions.hex_b8.hex_cb.Def_SharpMordellConjecture_Least

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture

def ExplicitConstantsForm : Prop :=
  Arithmetic.SmoothCurve.DiscIsPsi ∧ Arithmetic.SmoothCurve.SharpMordellDisc (Arithmetic.MilnorWood.nestedBound 24) ∧
    Arithmetic.SmoothCurve.DiscsOfWeil ∧ Least


