-- Prove2me | Definitions.hex_92.hex_32.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_ForModels
-- name    : BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_ForModels
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:06.473172+00:00
-- url     : https://prove2.me/theorems/9232b314-20b9-58f4-b918-1715f8ad78c5
-- title:
--   Properties holding for all models
-- statement:
--   Quantifies a property over all number fields, curves, models and positive integers $m$, as a proposition about each such model.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:189

import Mathlib
import Definitions.hex_72.hex_bb.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_IsModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BogomolovMiyaokaYau
noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurve
open scoped ENNReal NNReal TensorProduct

def ForModels (P : ∀ {E : Type} [Field E] [NumberField E] (C : SmoothCurve E) {𝒳 : Scheme.{0}}
    (_ : 𝒳 ⟶ Spec (.of (𝓞 E))) (_ : C.X ⟶ 𝒳) (_ : ℕ), Prop) : Prop := ∀ (E : Type) [Field E] [NumberField E]
  (C : SmoothCurve E) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳) (m : ℕ), IsModel C f i → 0 < m →
    P C f i m


