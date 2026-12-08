-- Prove2me | Definitions.hex_73.hex_92.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_SectionIdentities
-- name    : BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_SectionIdentities
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:57:09.783552+00:00
-- url     : https://prove2.me/theorems/7392255e-9092-53bd-aaff-01310c34bd9b
-- title:
--   Identities for global sections
-- statement:
--   Asserts several facts about models: charts have unique generators, global sections are characterised locally, and they form a finite module.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:194

import Mathlib
import Definitions.hex_92.hex_32.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_ForModels
import Definitions.hex_39.hex_91.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_GlobalSections

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BogomolovMiyaokaYau
noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurve
open scoped ENNReal NNReal TensorProduct

def SectionIdentities : Prop := ForModels fun {E} _ _ C {𝒳} f i m =>
  (∀ U δ, IsChart f U δ → U ≠ ⊥ → ∃ h, Function.Injective (restrict C i U h) ∧ ∃! ϑ : Ω[C.field⁄E],
    ∀ a, D E C.field (restrict C i U h a) = restrict C i U h (δ a) • ϑ) ∧
  (∀ ω, ω ∈ GlobalSections C f i m ↔ ∀ U h ϑ, IsGenerator C f i U h ϑ → ∃ a, ω = restrict C i U h a • Common.Arithmetic.SmoothCurve.power E m ϑ) ∧
  (∀ ω, ω ∈ GlobalSections C f i m ↔ ∀ y : 𝒳, ∃ U h ϑ a, y ∈ U ∧ IsGenerator C f i U h ϑ ∧ ω = restrict C i U h a • Common.Arithmetic.SmoothCurve.power E m ϑ) ∧
  Module.Finite (𝓞 E) (GlobalSections C f i m) ∧ Submodule.span E (GlobalSections C f i m : Set _) = C.pluriforms ∅ m


