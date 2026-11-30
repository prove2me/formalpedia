-- Prove2me | Definitions.hex_07.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuHomTail
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuHomTail
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T14:06:55.05377+00:00
-- url     : https://prove2.me/theorems/07176456-e0f0-5905-ad30-7f2636bf31b7
-- title:
--   Statements Mu Hom Tail
-- statement:
--   Definitions and structural lemmas for Statements Mu Hom Tail, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsMuHomTail.lean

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
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
def MuHomTail.Statement : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E) (O Lt : Type) [CommRing O] [AddCommGroup Lt]
    [Module O Lt] (X : ComponentSetting D O Lt),
    Tendsto (fun R : ℝ => ptsIntegral (e := D.n) (mCoordIdeal D.y) (fun _ => phMu X.H)
        (fun z => min (X.Cd.cuspWeight z) R))
      atTop (𝓝 (ptsIntegral (e := D.n) (mCoordIdeal D.y) (fun _ => phMu X.H) X.Cd.cuspWeight))
end GroundTheory.Heights₂.Heights.LowerBoundFree


