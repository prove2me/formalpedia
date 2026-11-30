-- Prove2me | Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:09:42.477486+00:00
-- url     : https://prove2.me/theorems/3b96a993-11ae-583a-84b5-ee39448cd720
-- title:
--   Is Pull Wedge
-- statement:
--   Definitions and structural lemmas for Is Pull Wedge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsPullWedge.lean

import Mathlib
import Definitions.hex_9c.hex_3d.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CompactConjugacyDomainLocal
import Definitions.hex_a6.hex_16.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PropZ
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Flat.CptIn
def IsPullWedge {Ω₀ Ω V₀ V : Type} [Field Ω₀] [Field Ω] [AddCommGroup V₀] [Module Ω₀ V₀] [AddCommGroup V] [Module Ω V]
    (i : Ω₀ →+* Ω) (j : V₀ →+ V) {n : ℕ} (a : ⋀[Ω₀]^n V₀) (a' : ⋀[Ω]^n V) : Prop :=
  ∀ (b : Fin n → V₀) (α : Ω₀), a = α • exteriorPower.ιMulti Ω₀ n b →
    a' = i α • exteriorPower.ιMulti Ω n fun k => j (b k)
section Comparison₂
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
  {U : Set (Xo.XF c)} {S : Finset ℕ} {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type}
  {y : (Σ k, J k) → Ω}
def IsTie (Z : CptOver Y U) (𝔐 : HodgeCpt Y S y) (i : Z.Ω →+* Ω) (j : Z.V →+ 𝔐.Li) : Prop :=
  Dominates 𝔐.ξ (Z.ξ₀ ≫ Y.j) 𝔐.f i ∧ i.comp Z.inc = 𝔐.cst ∧ IsExtOver i j ∧
    ∀ e, (𝔐.M.pt (j e)).left ≫ 𝔐.m.φ = spMap (dualMap i) ≫ (Z.M.pt e).left
end Comparison₂
end GlobalTheory.CompanionTheory.Ar.Flat.CptIn


