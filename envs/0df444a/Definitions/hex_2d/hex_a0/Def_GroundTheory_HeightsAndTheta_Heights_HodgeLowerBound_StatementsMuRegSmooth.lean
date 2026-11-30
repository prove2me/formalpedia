-- Prove2me | Definitions.hex_2d.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuRegSmooth
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuRegSmooth
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T14:06:24.786897+00:00
-- url     : https://prove2.me/theorems/2da06c00-6b4a-59fe-b4cd-c151101b8df4
-- title:
--   Statements Mu Reg Smooth
-- statement:
--   Definitions and structural lemmas for Statements Mu Reg Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsMuRegSmooth.lean

import Mathlib
import Definitions.hex_e5.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsStokesGeo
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
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
def MuRegSmooth.Statement : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E) (O Lt : Type) [CommRing O] [AddCommGroup Lt]
    [Module O Lt] (X : ComponentSetting D O Lt) (B : ℕ),
    ∀ᶠ t in 𝓝[>] (0 : ℝ), IsSmoothHerm (muReg X.H X.S B t)
namespace Line
end Line
end GroundTheory.Heights₂.Heights.LowerBoundFree


