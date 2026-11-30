-- Prove2me | Definitions.hex_06.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuRegMass
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuRegMass
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T14:07:09.463365+00:00
-- url     : https://prove2.me/theorems/066a2c92-7f1f-5729-85b7-08bfc94e6b6b
-- title:
--   Statements Mu Reg Mass
-- statement:
--   Definitions and structural lemmas for Statements Mu Reg Mass, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsMuRegMass.lean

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
def MuRegMass.Statement : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E) (O Lt : Type) [CommRing O] [AddCommGroup Lt]
    [Module O Lt] (X : ComponentSetting D O Lt) (B : ℕ),
    ∀ᶠ t in 𝓝[>] (0 : ℝ), geomDeg (mCoordIdeal D.y) (muReg X.H X.S B t) D.n = degMu X.H
end GroundTheory.Heights₂.Heights.LowerBoundFree


