-- Prove2me | Definitions.hex_39.hex_91.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_GlobalSections
-- name    : BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_GlobalSections
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:55:21.49385+00:00
-- url     : https://prove2.me/theorems/399100b6-5708-5dd5-87d0-0656c495352c
-- title:
--   Global pluricanonical sections
-- statement:
--   The submodule of tensor powers of differentials over the ring of integers lying in every local span of generator powers.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:171

import Mathlib
import Definitions.hex_a4.hex_2e.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_IsGenerator
import Definitions.hex_55.hex_3b.Def_Common_Arithmetic_SmoothCurve_power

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

def GlobalSections : Submodule (𝓞 E) (⨂[C.field]^m Ω[C.field⁄E]) := ⨅ (U : 𝒳.Opens) (h : genericPoint C.X ∈ i ⁻¹ᵁ U)
  (ϑ : Ω[C.field⁄E]) (_ : IsGenerator C f i U h ϑ), .span (𝓞 E) (.range fun a => restrict C i U h a • Common.Arithmetic.SmoothCurve.power E m ϑ)


