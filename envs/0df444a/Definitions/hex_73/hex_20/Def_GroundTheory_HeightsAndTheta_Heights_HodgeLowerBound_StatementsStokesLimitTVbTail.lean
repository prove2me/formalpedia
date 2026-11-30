-- Prove2me | Definitions.hex_73.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsStokesLimitTVbTail
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsStokesLimitTVbTail
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T14:08:14.585376+00:00
-- url     : https://prove2.me/theorems/7320b57d-a0c0-5858-a72f-9b491b8997c3
-- title:
--   Statements Stokes Limit TVb Tail
-- statement:
--   Definitions and structural lemmas for Statements Stokes Limit TVb Tail, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsStokesLimitTVbTail.lean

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
def StokesLimitTVbTail.Statement : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E) (O Lt : Type) [CommRing O] [AddCommGroup Lt]
    [Module O Lt] (X : ComponentSetting D O Lt) (B p q : ℕ),
    1 ≤ p → p ≤ q → ∀ δ : ℝ, 0 < δ → ∃ R t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      |X.Vb B p q t - ptsIntegral (mCoordIdeal D.y) (X.omN B p q t) (fun z => min (X.Cd.cuspWeight z) R / 2)| ≤ δ
namespace Line
open GroundTheory.Heights₂.Heights.Regular.ProjectiveLine
end Line
end GroundTheory.Heights₂.Heights.LowerBoundFree


