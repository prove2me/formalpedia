-- Prove2me | Definitions.hex_ef.hex_b4.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_IsFrame
-- name    : BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_IsFrame
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:57:09.74084+00:00
-- url     : https://prove2.me/theorems/efb47538-eef3-5246-aa4e-fe9b00c2f801
-- title:
--   Frame of global sections
-- statement:
--   A structure saying sections form a rank-$n$ linearly independent family, with a transcendental coordinate, and each equals a function times a power of the differential of that coordinate.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:174

import Mathlib
import Definitions.hex_39.hex_91.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_GlobalSections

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
variable [NumberField E] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳) (m : ℕ)

structure IsFrame {n : ℕ} (ξ : Fin n → GlobalSections C f i m) (s : Fin n → C.field) (t : C.field) : Prop where
  rank : finrank (𝓞 E) (GlobalSections C f i m) = n
  independent : LinearIndependent (𝓞 E) ξ
  coordinate : Transcendental E t
  eq : ∀ j, (ξ j).1 = s j • Common.Arithmetic.SmoothCurve.power E m (D E _ t)


