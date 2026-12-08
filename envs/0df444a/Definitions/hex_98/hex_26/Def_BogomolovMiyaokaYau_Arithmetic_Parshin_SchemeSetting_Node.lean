-- Prove2me | Definitions.hex_98.hex_26.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_Node
-- name    : BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_Node
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:49:57.433306+00:00
-- url     : https://prove2.me/theorems/9826b2ed-b4b8-5a8e-9654-b95e11e9d191
-- title:
--   Set of thick nodes in a fibre
-- statement:
--   The type of pairs of a geometric point over a prime and a multiplicity such that the point is a thick node of that multiplicity.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:224

import Mathlib
import Definitions.hex_3b.hex_5b.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_IsThick

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BogomolovMiyaokaYau
noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurve
open scoped ENNReal NNReal TensorProduct
section
variable {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) (P : Ideal A)

def Node [P.IsPrime] : Type := {q : (Spec (.of (AlgebraicClosure P.ResidueField)) ⟶ 𝒳) × ℕ //
  q.1 ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A _)) ∧ IsThick f P (q.1 (IsLocalRing.closedPoint _)) q.2}


