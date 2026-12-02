-- Prove2me | Definitions.hex_e0.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ImportsFurther
-- name    : GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ImportsFurther
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T11:35:57.258943+00:00
-- url     : https://prove2.me/theorems/e0014850-1bfb-5193-b0b9-dcc8a5e213e2
-- title:
--   Imports Further
-- statement:
--   Definitions and structural lemmas for Imports Further, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/ImportsFurther.lean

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
def UnitaryMinkowskiBound.Statement : Prop :=
  ∀ {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
    [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] {Em : Type} [Field Em] [NumberField Em] [IsCMField Em] (D : FullerData II Ψ K ι Ω E Em),
    ∀ z ∈ D.Xo, ∀ I : Submodule (𝓞 Em) (Fin D.N → Em), I ≤ D.herm.L →
      ∀ (ρ : ℕ) (v : Fin ρ → Fin D.N → Em), IsNzFamily I ρ v →
        (D.lam1 z / Real.sqrt (2 * D.f * ρ)) ^ (2 * D.f * ρ) ≤ D.covolZ z I
end GroundTheory.Heights₂.Heights.NineStatements


