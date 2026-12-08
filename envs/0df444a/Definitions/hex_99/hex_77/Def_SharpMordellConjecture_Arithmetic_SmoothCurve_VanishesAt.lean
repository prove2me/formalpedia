-- Prove2me | Definitions.hex_99.hex_77.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_VanishesAt
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_VanishesAt
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:45.381482+00:00
-- url     : https://prove2.me/theorems/997756ad-aadc-5d38-97fc-1340f21ce91b
-- title:
--   Function vanishes at a point
-- statement:
--   A predicate that a function on an integral scheme lies in the maximal ideal of the stalk at a point.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:321

import Mathlib
import Definitions.hex_eb.hex_15.Def_SharpMordellConjecture_Arithmetic_SmoothCurve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module IntermediateField NumberField Polynomial
open scoped LaurentSeries

def VanishesAt {X : Scheme.{0}} [IsIntegral X] (x : X) (f : X.functionField) : Prop :=
  ∃ a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x), algebraMap _ X.functionField a = f


