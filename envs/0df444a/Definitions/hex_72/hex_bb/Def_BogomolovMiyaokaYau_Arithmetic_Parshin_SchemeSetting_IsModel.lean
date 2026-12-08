-- Prove2me | Definitions.hex_72.hex_bb.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_IsModel
-- name    : BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_IsModel
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:01.762954+00:00
-- url     : https://prove2.me/theorems/72bb85f7-7c8b-5097-8b87-10b3d13d39bc
-- title:
--   Model of a curve
-- statement:
--   A structure for a morphism of schemes over $\mathrm{Spec}\,R$ containing the curve as its generic fibre, and requiring it to be proper, flat, geometrically reduced, and nodal charts around every point.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:146

import Mathlib
import Definitions.hex_16.hex_b8.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_IsChart

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BogomolovMiyaokaYau
noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurve
open scoped ENNReal NNReal TensorProduct
section
variable {E : Type} [Field E] (C : SmoothCurve E)

structure IsModel {R : Type} [CommRing R] [Algebra R E] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of R)) (i : C.X ⟶ 𝒳) :
    Prop where
  fibre : IsPullback i C.hom f (Spec.map (CommRingCat.ofHom (algebraMap R E)))
  proper : IsProper f
  flat : Flat f
  reduced : GeometricallyReduced f
  nodes : ∀ y, ∃ U δ, y ∈ U ∧ IsChart f U δ


