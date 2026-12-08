-- Prove2me | Definitions.hex_e4.hex_1e.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsExpansion
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_IsExpansion
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:49:33.663552+00:00
-- url     : https://prove2.me/theorems/e41e658f-a64c-527c-a5cf-ecacf55c0658
-- title:
--   Expansion of a curve at a point
-- statement:
--   A predicate on an algebra map from the function field to Laurent series saying some element has order 1 and the elements of order at least 0 are exactly the local ring at the point.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:294

import Mathlib
import Definitions.hex_7c.hex_11.Def_Common_Arithmetic_SmoothCurve_localRing
import Definitions.hex_f3.hex_d5.Def_SharpMordellConjecture_Arithmetic_MilnorWood_IsPointedCurve
import Definitions.hex_dd.hex_c6.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Point_centre
import Definitions.hex_ea.hex_17.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_instAlgebraField

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open MilnorWood Module IntermediateField NumberField
open scoped LaurentSeries

def IsExpansion {F : Type} [Field F] {C : SmoothCurve F} (x : C.Point) (j : C.field →ₐ[F] F⸨X⸩) : Prop :=
  (∃ t, (j t).order = 1) ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ Common.Arithmetic.SmoothCurve.localRing x.centre


