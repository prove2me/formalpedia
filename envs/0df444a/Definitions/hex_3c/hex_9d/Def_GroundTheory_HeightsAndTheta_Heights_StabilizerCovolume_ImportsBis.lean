-- Prove2me | Definitions.hex_3c.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ImportsBis
-- name    : GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ImportsBis
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T11:35:54.140894+00:00
-- url     : https://prove2.me/theorems/3c9ded86-af2e-5691-a1d9-1d595b51486d
-- title:
--   Imports Bis
-- statement:
--   Definitions and structural lemmas for Imports Bis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/ImportsBis.lean

import Mathlib
import Definitions.hex_d6.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CocycleZeroMemInvariants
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
def UnitaryCovolume.Statement : Prop :=
  ∀ {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
    [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] (D : FullerData II Ψ K ι Ω E Em),
    ∀ z ∈ D.Xo, ∀ I : Submodule (𝓞 Em) (Fin D.N → Em), I ≤ D.herm.L → D.herm.IsIso I → D.herm.IsSat I →
      ∀ (ρ : ℕ) (v : Fin ρ → Fin D.N → Em), IsNzFamily I ρ v →
        D.covolZ z I = D.nz z I * rootDiscr Em ^ (D.f * ρ)
end GroundTheory.Heights₂.Heights.NineStatements


