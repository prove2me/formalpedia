-- Prove2me | Definitions.hex_c1.hex_77.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FinConstFor
-- name    : Development_AutomorphicSpectrum_Statements_GeometryStatements_FinConstFor
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:56:10.667833+00:00
-- url     : https://prove2.me/theorems/c17746b9-6756-4a70-a9e9-936036180517
-- title:
--   Fin Const For
-- statement:
--   Definitions and structural lemmas for Fin Const For, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/FinConstFor.lean

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_67.hex_b6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EigenvectorLieDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
def IsHostRange {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) : Prop :=
  GlobalTheory.IndefiniteRowSideFullHecke.EigenvectorLieDegree.IsHostField H ∧
    ∃ q₁ : ℕ, q₁.Prime ∧ ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ discr E → ℓ = 2 ∨ ℓ = q₁ ∨ ℓ = H.d
def FinConstFor {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) : Prop :=
  ∀ (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (β : O →+* c.F) (Y : Model Xo c β) (U : Set (Xo.XF c)) (Z : CptOver Y U) (τ : E →+* ℂ)
    (p : Nat.Primes) (κ : c.F →+* ℂ_[p]) (φ : FrameFn Xo c), τ (H.rt : E) = H.rt0 → Function.Injective β →
    (∀ x : c.F, ‖κ x‖ ≤ 1 ↔ x ∈ β.range) → Y.SplitFibres → Y.N3 → Z.IsGeom → FlatOnModel Z τ φ →
    IsLineFn U τ φ → ∃ t : ℝ, HasFinNorm U τ φ p κ t
def FinConst : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E), IsHostRange H → FinConstFor H
def FinConstAll : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E), FinConstFor H
end GlobalTheory.CompanionTheory.Ar.Flat


