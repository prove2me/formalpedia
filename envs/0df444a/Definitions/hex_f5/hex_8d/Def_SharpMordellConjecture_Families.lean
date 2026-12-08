-- Prove2me | Definitions.hex_f5.hex_8d.Def_SharpMordellConjecture_Families
-- name    : SharpMordellConjecture_Families
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:04:33.411882+00:00
-- url     : https://prove2.me/theorems/f58ddb5a-213e-5a0c-9c3a-f6ae951fa6c1
-- title:
--   Families statements
-- statement:
--   A conjunction of the pointed height bound, the divisor forms bound, and the splitting properties.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:774

import Mathlib
import Definitions.hex_2a.hex_38.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_DivisorForms
import Definitions.hex_5f.hex_09.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_PointedHeight
import Definitions.hex_e9.hex_87.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_SplittingProperties

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture

def Families : Prop :=
  (∀ g n : ℕ, 2 < 2 * g + n → Arithmetic.SmoothCurve.PointedHeight g n) ∧
  Arithmetic.SmoothCurve.DivisorForms ∧
  Arithmetic.SmoothCurve.SplittingProperties


