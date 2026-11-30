-- Prove2me | Definitions.hex_3b.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ShortIsotropic
-- name    : GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ShortIsotropic
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T10:08:45.38567+00:00
-- url     : https://prove2.me/theorems/3b6fcc63-f9fa-482b-bf79-3fdd92a793a4
-- title:
--   Short Isotropic
-- statement:
--   Definitions and structural lemmas for Short Isotropic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/ShortIsotropic.lean

import Mathlib
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
section Herm
variable {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {Ψ : Type} [Fintype Ψ] {N j : ℕ}
def HermDatum.IsWittPoint (A : HermDatum Em Ψ N j) (P : Ψ → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ τ, (P τ)ᴴ * A.H.map (A.emb τ) * P τ = signMat N j
def HermDatum.hodgeNormSq (A : HermDatum Em Ψ N j) (P : Ψ → Matrix (Fin N) (Fin N) ℂ) (v : Fin N → Em) : ℝ :=
  ∑ τ, 2 * ‖A.emb τ A.ξ‖ * ∑ c, ‖((P τ)⁻¹ *ᵥ fun a => A.emb τ (v a)) c‖ ^ 2
def HermDatum.hodgeNorm (A : HermDatum Em Ψ N j) (P : Ψ → Matrix (Fin N) (Fin N) ℂ) (v : Fin N → Em) : ℝ :=
  Real.sqrt (A.hodgeNormSq P v)
def HermDatum.shortSpan (A : HermDatum Em Ψ N j) (P : Ψ → Matrix (Fin N) (Fin N) ℂ) (r : ℝ) :
    Submodule (𝓞 Em) (Fin N → Em) :=
  Submodule.span (𝓞 Em) {v | v ∈ A.L ∧ A.hodgeNorm P v < r}
variable (Em) in

def IntegralBasisBound (vr : ℝ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (a : κ → 𝓞 Em), Fintype.card κ = Module.finrank ℚ Em ∧
    LinearIndependent ℚ (fun i => (a i : Em)) ∧ ∀ i (σ : Em →+* ℂ), ‖σ (a i)‖ ≤ vr
end Herm
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
def ShortIsotropic.Statement (D : FullerData II Ψ K ι Ω E Em) : Prop :=
  ∀ z ∈ mcPts (mCoordIdeal D.y) \ D.Bd, ∀ vr : ℝ, IntegralBasisBound Em vr →
    D.herm.IsIso (D.herm.shortSpan (D.per z) (Real.sqrt vr)⁻¹)
namespace ShortIsotropic
section Herm
variable {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] {Ψ : Type} [Fintype Ψ] {N j : ℕ}
end Herm
end ShortIsotropic
namespace ShortIsotropic
end ShortIsotropic
end GroundTheory.Heights₂.Heights.NineStatements


