-- Prove2me | Definitions.hex_5c.hex_1f.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_restrict
-- name    : BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_restrict
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:49.529526+00:00
-- url     : https://prove2.me/theorems/5c1ff6e8-52d6-5c41-a360-4a31652ee34a
-- title:
--   Restriction of sections to a curve
-- statement:
--   The ring map from sections over an open set of a scheme to the function field of a curve mapping into it.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:143

import Mathlib
import Definitions.hex_48.hex_2c.Def_BogomolovMiyaokaYau_Arithmetic_SmoothCurve_field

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

def restrict {𝒳 : Scheme.{0}} (i : C.X ⟶ 𝒳) (U : 𝒳.Opens) (h : genericPoint C.X ∈ i ⁻¹ᵁ U) : Γ(𝒳, U) →+* C.field :=
  (i.app U ≫ C.X.presheaf.germ _ _ h).hom


