-- Prove2me | Definitions.hex_9e.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuModelPointSteps
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuModelPointSteps
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:47:41.679635+00:00
-- url     : https://prove2.me/theorems/9e46c1e3-e50f-4437-822e-5f47851c619d
-- title:
--   Statements Mu Model Point Steps
-- statement:
--   Definitions and structural lemmas for Statements Mu Model Point Steps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsMuModelPointSteps.lean

import Mathlib
import Definitions.hex_e8.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PlueckerCoordinates_IsHodgeFibrePt
import Definitions.hex_0c.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PlueckerCoordinates_FlagLine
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
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
def IsHodgeFrame (D : ComponentDataHodge II Ψ K ι Ω E) (τ : Ψ) (b : Fin D.N → E τ) : Prop :=
  ∃ (c : (k : K) → ι k) (f : Ω), IsFrameOver D.y (D.W τ) c f b ∧
    Submodule.span Ω (b '' {i | (i : ℕ) < D.j}) = D.F τ
variable [DecidableEq Ψ] {D : ComponentDataHodge II Ψ K ι Ω E}
def muPointOf (P : PlueckerData D) (b : ∀ τ, Fin D.N → E τ) : (Σ k : MuBlocks D, ιMu P k) → Ω
  | ⟨Sum.inl k, i⟩ => D.y ⟨k, i⟩
  | ⟨Sum.inr (Sum.inl τ), m⟩ => P.gen τ (jIdx D) m (b τ ∘ Fin.castLE (jIdx D).isLt)
  | ⟨Sum.inr (Sum.inr τ), m⟩ => P.gen τ (lastIdx D) m (b τ ∘ Fin.castLE (lastIdx D).isLt)
def MuPointVanish.Statement : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentDataHodge II Ψ K ι Ω E) (P : PlueckerData D)
    (b : ∀ τ, Fin D.N → E τ), (∀ τ, IsHodgeFrame D τ (b τ)) →
    ∀ G ∈ mCoordIdeal (muPointOf P b), ∀ u ∈ muPts P, eval u (map (Int.castRingHom ℂ) G) = 0
def MuPointDense.Statement : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentDataHodge II Ψ K ι Ω E) (P : PlueckerData D)
    (b : ∀ τ, Fin D.N → E τ), (∀ τ, IsHodgeFrame D τ (b τ)) →
    PXmu P ≤ mCoordIdeal (muPointOf P b)
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree


