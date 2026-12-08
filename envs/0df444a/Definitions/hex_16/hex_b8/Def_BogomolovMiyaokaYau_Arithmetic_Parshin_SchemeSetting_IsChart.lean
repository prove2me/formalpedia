-- Prove2me | Definitions.hex_16.hex_b8.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_IsChart
-- name    : BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_IsChart
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:02.716582+00:00
-- url     : https://prove2.me/theorems/16b8a605-8db1-54bb-8e5c-0196bfe2f21a
-- title:
--   Chart condition for a morphism of schemes
-- statement:
--   Holds when an open set $U$ maps into an affine open of the base and the derivation $\delta$ on sections is a dualising, nodal derivation over that base.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:135

import Mathlib
import Definitions.hex_bc.hex_8d.Def_BogomolovMiyaokaYau_Arithmetic_SmoothCurve
import Definitions.hex_56.hex_bc.Def_Common_Arithmetic_SmoothCurve_IsDualising
import Definitions.hex_19.hex_82.Def_Common_Arithmetic_SmoothCurve_IsNodal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BogomolovMiyaokaYau
noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurve
open scoped ENNReal NNReal TensorProduct

def IsChart {𝒳 T : Scheme.{0}} (f : 𝒳 ⟶ T) (U : 𝒳.Opens) (δ : Γ(𝒳, U) → Γ(𝒳, U)) : Prop :=
  ∃ (V : T.Opens) (h : U ≤ f ⁻¹ᵁ V), IsAffineOpen U ∧ IsAffineOpen V ∧ letI := (f.appLE V U h).hom.toAlgebra
    ∃ d : Derivation Γ(T, V) Γ(𝒳, U) Γ(𝒳, U), (∀ a, d a = δ a) ∧ Common.Arithmetic.SmoothCurve.IsDualising d ∧ Common.Arithmetic.SmoothCurve.IsNodal d


