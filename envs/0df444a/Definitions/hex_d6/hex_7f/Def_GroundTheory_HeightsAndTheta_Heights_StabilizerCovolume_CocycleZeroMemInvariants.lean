-- Prove2me | Definitions.hex_d6.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CocycleZeroMemInvariants
-- name    : GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CocycleZeroMemInvariants
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T10:09:07.855644+00:00
-- url     : https://prove2.me/theorems/d67fd58a-ed09-591b-aeb7-0c630c4e8821
-- title:
--   Cocycle Zero Mem Invariants
-- statement:
--   Definitions and structural lemmas for Cocycle Zero Mem Invariants, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/CocycleZeroMemInvariants.lean

import Mathlib
import Definitions.hex_47.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ULogBound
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
def IsZBasis {Em : Type} [Field Em] [NumberField Em] {N : ℕ} (I : Submodule (𝓞 Em) (Fin N → Em)) {m : ℕ}
    (b : Fin m → Fin N → Em) : Prop :=
  LinearIndependent ℤ b ∧ ∀ v, v ∈ I ↔ v ∈ Submodule.span ℤ (Set.range b)
namespace FullerData
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em]
  (D : FullerData II Ψ K ι Ω E Em)
def hodgeInner (z : (Σ k, ι k) → ℂ) (v w : Fin D.N → Em) : ℝ :=
  ∑ τ, 2 * ‖D.herm.emb τ D.herm.ξ‖ *
    (∑ a, starRingEnd ℂ (((D.per z τ)⁻¹ *ᵥ fun b => D.herm.emb τ (v b)) a) *
      ((D.per z τ)⁻¹ *ᵥ fun b => D.herm.emb τ (w b)) a).re
open Classical in

def covolZ (z : (Σ k, ι k) → ℂ) (I : Submodule (𝓞 Em) (Fin D.N → Em)) : ℝ :=
  if h : ∃ m, ∃ b : Fin m → Fin D.N → Em, IsZBasis I b then
    Real.sqrt (Matrix.of fun k l => D.hodgeInner z (h.choose_spec.choose k) (h.choose_spec.choose l)).det
  else 0
end FullerData
namespace UnitaryIsotropicLineExample
open GroundTheory.Heights₂.Heights.NineStatements.Gauss
abbrev z0 : (Σ _ : Unit, Fin 2) → ℂ := Line.chartBase 0
abbrev e11 : Fin 2 → Em := fun _ => 1
def isoLine : Submodule (𝓞 Em) (Fin 2 → Em) := Submodule.span (𝓞 Em) {e11}
end UnitaryIsotropicLineExample
end GroundTheory.Heights₂.Heights.NineStatements


