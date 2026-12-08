-- Prove2me | Definitions.hex_d3.hex_56.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_NodeIdentities
-- name    : BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_NodeIdentities
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:52:04.456627+00:00
-- url     : https://prove2.me/theorems/d3560c83-91db-54e6-a9ac-f5f262f9f701
-- title:
--   Identities for nodes
-- statement:
--   Asserts that, for models over Dedekind domains, non-smooth points are exactly thick nodes with a unique multiplicity, and that there are finitely many nodes overall.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:229

import Mathlib
import Definitions.hex_72.hex_bb.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_IsModel
import Definitions.hex_98.hex_26.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_Node

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BogomolovMiyaokaYau
noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurve
open scoped ENNReal NNReal TensorProduct

def NodeIdentities : Prop := ∀ (E A : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
  [IsFractionRing A E] (C : SmoothCurve E) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of A)) (i : C.X ⟶ 𝒳), IsModel C f i →
    (∀ y, (¬(f.stalkMap y).hom.FormallySmooth ↔ ∃ m, IsThick f (f y).asIdeal y m) ∧
      ∀ m, IsThick f (f y).asIdeal y m → 0 < m ∧ (∀ m', IsThick f (f y).asIdeal y m' → m' = m) ∧
        ∀ π ∈ (f y).asIdeal, π ∉ (f y).asIdeal ^ 2 → IsNode f y (π ^ m)) ∧
    Finite (Σ P : PrimeSpectrum A, Node f P.asIdeal)


