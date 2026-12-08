-- Prove2me | Definitions.hex_0d.hex_72.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_PairFunction
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_PairFunction
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:17.226486+00:00
-- url     : https://prove2.me/theorems/0d722d3a-7562-5330-88bc-c8a7d6030fc6
-- title:
--   Function on pointed pairs
-- statement:
--   The type of real-valued functions defined on pointed curve pairs over every number field.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:602

import Mathlib
import Definitions.hex_be.hex_3e.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField Height IsDedekindDomain

def PairFunction : Type 1 := ∀ (F : Type) [Field F] [NumberField F], Pair F → ℝ


