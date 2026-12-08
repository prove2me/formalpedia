-- Prove2me | Definitions.hex_01.hex_d0.Def_BogomolovMiyaokaYau_Arithmetic_SmoothCurve_IsBaseChange
-- name    : BogomolovMiyaokaYau_Arithmetic_SmoothCurve_IsBaseChange
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:51.691964+00:00
-- url     : https://prove2.me/theorems/01d04105-9f0b-5677-a20d-df3571bb5c4f
-- title:
--   Curve is a base change of another
-- statement:
--   A predicate saying a morphism of curves $C' \to C$ makes $C'$ the base change of $C$ along a field extension $F \to E$, expressed as a pullback square.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:88

import Mathlib
import Definitions.hex_bc.hex_8d.Def_BogomolovMiyaokaYau_Arithmetic_SmoothCurve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BogomolovMiyaokaYau
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField MeasureTheory PiTensorProduct KaehlerDifferential
open scoped LaurentSeries TensorProduct ENNReal
variable {F : Type} [Field F] (C : SmoothCurve F)
variable {C}

def IsBaseChange {E : Type} [Field E] [Algebra F E] {C' : SmoothCurve E} (p : C'.X ⟶ C.X) : Prop :=
  IsPullback p C'.hom C.hom (Spec.map (CommRingCat.ofHom (algebraMap F E)))


