-- Prove2me | Definitions.hex_b9.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsStokesLimitTVbTrunc
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsStokesLimitTVbTrunc
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T14:08:30.028127+00:00
-- url     : https://prove2.me/theorems/b95c79ef-4c74-5a98-a7cf-21eeed90e1f9
-- title:
--   Statements Stokes Limit TVb Trunc
-- statement:
--   Definitions and structural lemmas for Statements Stokes Limit TVb Trunc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsStokesLimitTVbTrunc.lean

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
def StokesLimitTVbTrunc.Statement : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E) (O Lt : Type) [CommRing O] [AddCommGroup Lt]
    [Module O Lt] (X : ComponentSetting D O Lt) (B p q : ℕ) (R : ℝ),
    1 ≤ p → p ≤ q → ∃ L : ℝ,
      Tendsto (fun t => ptsIntegral (mCoordIdeal D.y) (X.omN B p q t) (fun z => min (X.Cd.cuspWeight z) R / 2))
        (𝓝[>] 0) (𝓝 L)
namespace Line
open GroundTheory.Heights₂.Heights.Regular.ProjectiveLine
end Line
end GroundTheory.Heights₂.Heights.LowerBoundFree


