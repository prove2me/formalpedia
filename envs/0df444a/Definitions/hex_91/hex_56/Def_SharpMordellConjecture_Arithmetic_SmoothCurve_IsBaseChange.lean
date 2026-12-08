-- Prove2me | Definitions.hex_91.hex_56.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsBaseChange
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_IsBaseChange
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:07.556091+00:00
-- url     : https://prove2.me/theorems/9156498c-2aa8-5408-87b3-e4b25e1b6e35
-- title:
--   Curve is a base change of another
-- statement:
--   A predicate saying a morphism of curves $C' \to C$ makes $C'$ the base change of $C$ along a field extension $F \to E$, expressed as a pullback square.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:443

import Mathlib
import Definitions.hex_be.hex_3e.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair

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

def IsBaseChange {E : Type} [Field E] [Algebra F E] {C' : SmoothCurve E} (p : C'.X ⟶ C.X) : Prop :=
  IsPullback p C'.hom C.hom (Spec.map (CommRingCat.ofHom (algebraMap F E)))


