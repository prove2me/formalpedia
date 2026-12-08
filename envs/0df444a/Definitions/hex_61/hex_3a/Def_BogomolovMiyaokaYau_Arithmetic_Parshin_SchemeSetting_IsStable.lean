-- Prove2me | Definitions.hex_61.hex_3a.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_IsStable
-- name    : BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_IsStable
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:55:14.965595+00:00
-- url     : https://prove2.me/theorems/613ad3d0-cd9f-5a18-a21e-a0c730ced7a5
-- title:
--   Stable model
-- statement:
--   A model of a curve together with, at every point, a pluricanonical form that locally equals a generator power up to a section whose nonvanishing locus is a basic open.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:158

import Mathlib
import Definitions.hex_a4.hex_2e.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_IsGenerator
import Definitions.hex_72.hex_bb.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_IsModel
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

def IsStable {R : Type} [CommRing R] [Algebra R E] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of R)) (i : C.X ⟶ 𝒳) : Prop :=
  IsModel C f i ∧ ∀ y, ∃ n > 0, ∃ (ω : ⨂[C.field]^n Ω[C.field⁄E]) (W : 𝒳.Opens), y ∈ W ∧ IsAffineOpen W ∧
    ∀ U h ϑ, IsGenerator C f i U h ϑ → ∃ a, ω = restrict C i U h a • Common.Arithmetic.SmoothCurve.power E n ϑ ∧ U ⊓ W = 𝒳.basicOpen a


