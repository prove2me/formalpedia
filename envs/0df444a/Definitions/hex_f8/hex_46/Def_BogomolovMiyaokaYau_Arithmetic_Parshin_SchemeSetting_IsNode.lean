-- Prove2me | Definitions.hex_f8.hex_46.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_IsNode
-- name    : BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_IsNode
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:39.400029+00:00
-- url     : https://prove2.me/theorems/f8463a05-06bd-5938-8d23-3d8965f611e4
-- title:
--   Node of a morphism at a point
-- statement:
--   A predicate that holds when, after etale base changes, a point has a neighbourhood modelled on the node ring with parameter $b$.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:213

import Mathlib
import Definitions.hex_1c.hex_db.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_NodeRing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BogomolovMiyaokaYau
noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurve
open scoped ENNReal NNReal TensorProduct

def IsNode {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) (y : 𝒳) (b : A) : Prop :=
  ∃ (Y : Scheme.{0}) (u : Y ⟶ 𝒳) (v : Y ⟶ Spec (.of (NodeRing b))) (z : Y), Etale u ∧ Etale v ∧
    u ≫ f = v ≫ Spec.map (CommRingCat.ofHom (algebraMap A _)) ∧ u z = y ∧
      ∀ j, Ideal.Quotient.mk _ (MvPolynomial.X j) ∈ (v z).asIdeal


