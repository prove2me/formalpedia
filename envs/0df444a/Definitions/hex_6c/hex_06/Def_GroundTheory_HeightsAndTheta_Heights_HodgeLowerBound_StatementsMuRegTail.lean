-- Prove2me | Definitions.hex_6c.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuRegTail
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuRegTail
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T14:07:21.724687+00:00
-- url     : https://prove2.me/theorems/6c06e6a3-c8ed-5c46-9916-3c8d7a2cc1bd
-- title:
--   Statements Mu Reg Tail
-- statement:
--   Definitions and structural lemmas for Statements Mu Reg Tail, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsMuRegTail.lean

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
def MuRegTail.Statement : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E) (O Lt : Type) [CommRing O] [AddCommGroup Lt]
    [Module O Lt] (X : ComponentSetting D O Lt) (B : ℕ) (δ : ℝ), 0 < δ →
    ∀ᶠ R in atTop, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |ptsIntegral (e := D.n) (mCoordIdeal D.y) (fun _ z => Real.log ((muReg X.H X.S B t).h z))
          X.Cd.cuspWeight -
        ptsIntegral (e := D.n) (mCoordIdeal D.y) (fun _ z => Real.log ((muReg X.H X.S B t).h z))
          (fun z => min (X.Cd.cuspWeight z) R)| ≤ δ
end GroundTheory.Heights₂.Heights.LowerBoundFree


