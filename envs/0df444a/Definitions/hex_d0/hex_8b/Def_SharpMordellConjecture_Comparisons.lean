-- Prove2me | Definitions.hex_d0.hex_8b.Def_SharpMordellConjecture_Comparisons
-- name    : SharpMordellConjecture_Comparisons
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:08:00.71087+00:00
-- url     : https://prove2.me/theorems/d08bce85-f5fa-57c1-b2ff-ea0d1baf5edf
-- title:
--   Comparisons
-- statement:
--   A conjunction of completeness, comparability, the first-to-second height statement, and sharp Mordell with a nested bound.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:755

import Mathlib
import Definitions.hex_c5.hex_6f.Def_SharpMordellConjecture_Arithmetic_MilnorWood_nestedBound
import Definitions.hex_6a.hex_d2.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Comparable
import Definitions.hex_fc.hex_73.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Complete
import Definitions.hex_6f.hex_1d.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_PsiOfOne
import Definitions.hex_4c.hex_64.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_SharpMordellAllWith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture

def Comparisons : Prop :=
  Arithmetic.SmoothCurve.Complete ∧ Arithmetic.SmoothCurve.Comparable ∧ Arithmetic.SmoothCurve.PsiOfOne ∧
    Arithmetic.SmoothCurve.SharpMordellAllWith (Arithmetic.MilnorWood.nestedBound 24)


