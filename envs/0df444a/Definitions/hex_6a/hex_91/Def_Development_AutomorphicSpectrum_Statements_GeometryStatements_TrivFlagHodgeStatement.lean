-- Prove2me | Definitions.hex_6a.hex_91.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_TrivFlagHodgeStatement
-- name    : Development_AutomorphicSpectrum_Statements_GeometryStatements_TrivFlagHodgeStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T10:25:55.376904+00:00
-- url     : https://prove2.me/theorems/6a912ef6-743c-57eb-b546-a0a73fe42af8
-- title:
--   Triv Flag Hodge Statement
-- statement:
--   Definitions and structural lemmas for Triv Flag Hodge Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/TrivFlagHodgeStatement.lean

import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar.Num
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal)
def TrivFlagHodgeStatement : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l)
    (c : Coeff l) (O₀ : Type) [CommRing O₀] (β : O₀ →+* c.F) (Y : Model Xo c β) (S : Finset ℕ) (Ω : Type) [Field Ω]
    (K : Type) [Fintype K] [DecidableEq K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω)
    (𝔐 : HodgeCpt Y S y) (d : ℕ), IsArithVar (mCoordIdeal y) (d + 1) →
    ∀ (Fl : 𝔐.Flag) (x : CMType H × Fin (D.p + D.q) → K → ℤ) (e : CMType H × Fin (D.p + D.q) → Ω),
      Fl.RootLines x e → ∀ p ∈ S, HT.HTFree 𝔐 p →
      letI := 𝔐.constAlg
      AtPlacesOver (𝓞 c.F) Ω p fun O _ _ _ _ => ∀ τ W, IsFibreComp (pointIdeal O y) W →
        TrivFlagAt W fun i : Fin (D.p + D.q) => x (τ, i)
end GlobalTheory.CompanionTheory.Ar


