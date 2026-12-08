-- Prove2me | Definitions.hex_49.hex_f8.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_IsPolynomial
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_IsPolynomial
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:52:03.386403+00:00
-- url     : https://prove2.me/theorems/49f813d8-0b27-53f0-b672-ea7e09ccdbd4
-- title:
--   Polynomial generating the divisor
-- statement:
--   A predicate that $u$ generates the function field, is not in the local ring at the marked point, and that the monic polynomial $f$ has divisibility matching vanishing at the divisor points.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:349

import Mathlib
import Definitions.hex_7c.hex_11.Def_Common_Arithmetic_SmoothCurve_localRing
import Definitions.hex_40.hex_39.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_IsIdeal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open MilnorWood CategoryTheory AlgebraicGeometry Module IntermediateField NumberField Polynomial
open scoped LaurentSeries
variable {F : Type} [Field F]
namespace Pair
variable (P : Pair F)

def IsPolynomial (u : P.C.field) (f : F[X]) : Prop := F⟮u⟯ = ⊤ ∧ u ∉ Common.Arithmetic.SmoothCurve.localRing P.x.centre ∧ f.Monic ∧
  ∀ p : F[X], f ∣ p ↔ ∀ y ∈ P.Δ, VanishesAt y (aeval u p)


