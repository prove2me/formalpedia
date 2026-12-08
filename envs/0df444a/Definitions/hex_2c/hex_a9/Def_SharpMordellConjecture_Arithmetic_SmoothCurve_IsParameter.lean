-- Prove2me | Definitions.hex_2c.hex_a9.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsParameter
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_IsParameter
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:31.622721+00:00
-- url     : https://prove2.me/theorems/2ca97981-fdb7-5fc2-90a4-7843ba20d6ab
-- title:
--   Local parameter at a point
-- statement:
--   A predicate that $t$ generates the maximal ideal at a point, meaning functions vanishing there are exactly the multiples of $t$ by local functions.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:431

import Mathlib
import Definitions.hex_7c.hex_11.Def_Common_Arithmetic_SmoothCurve_localRing
import Definitions.hex_be.hex_3e.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair
import Definitions.hex_99.hex_77.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_VanishesAt
import Definitions.hex_f0.hex_7a.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_field

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField MeasureTheory PiTensorProduct KaehlerDifferential
open scoped LaurentSeries TensorProduct ENNReal
variable {F : Type} [Field F] (C : SmoothCurve F)
variable {C}

def IsParameter (x : C.Point) (t : C.field) : Prop := ∀ f, VanishesAt x.centre f ↔ ∃ a ∈ Common.Arithmetic.SmoothCurve.localRing x.centre, f = t * a


