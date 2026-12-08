-- Prove2me | Definitions.hex_40.hex_39.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_IsIdeal
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_IsIdeal
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:07.207366+00:00
-- url     : https://prove2.me/theorems/40396d8e-eccc-5dec-9f75-fa54c90aaa4c
-- title:
--   Ideal cut out by a divisor
-- statement:
--   A predicate that an ideal of the regular ring consists of those elements whose corresponding functions vanish at every point of the finite set.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:346

import Mathlib
import Definitions.hex_52.hex_db.Def_SharpMordellConjecture_Arithmetic_MilnorWood_regularOff
import Definitions.hex_be.hex_3e.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair
import Definitions.hex_99.hex_77.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_VanishesAt
import Definitions.hex_ea.hex_17.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_instAlgebraField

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

def IsIdeal (j : P.C.field →ₐ[F] F⸨X⸩) (I : Ideal (regularOff j)) : Prop :=
  ∀ f (a : regularOff j), j f = a.1 → (a ∈ I ↔ ∀ y ∈ P.Δ, VanishesAt y f)


