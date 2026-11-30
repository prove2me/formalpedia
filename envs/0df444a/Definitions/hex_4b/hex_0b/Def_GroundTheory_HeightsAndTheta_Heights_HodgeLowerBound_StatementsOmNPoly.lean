-- Prove2me | Definitions.hex_4b.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsOmNPoly
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsOmNPoly
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T14:07:03.508623+00:00
-- url     : https://prove2.me/theorems/4b0b50c3-bb26-532b-b0a6-52ef932cc70a
-- title:
--   Statements Om NPoly
-- statement:
--   Definitions and structural lemmas for Statements Om NPoly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsOmNPoly.lean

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
def OmNPoly.Statement : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E) (O Lt : Type) [CommRing O] [AddCommGroup Lt]
    [Module O Lt] (X : ComponentSetting D O Lt) (B : ℕ),
    IsIntersectionSystem II → ArLimExists X.H X.S B →
      ∃ v d : ℕ → ℝ → ℝ,
        v 0 = (fun t => ptsIntegral (e := D.n) (mCoordIdeal D.y)
          (fun _ z => Real.log ((muReg X.H X.S B t).h z)) (fun z => X.Cd.cuspWeight z / 2)) ∧
        d 0 = (fun t => geomDeg (mCoordIdeal D.y) (muReg X.H X.S B t) D.n) ∧
        ∀ q : ℕ, 1 ≤ q → ∀ᶠ t in 𝓝[>] (0 : ℝ),
          X.Vb B 1 q t = ∑ i ∈ Finset.range (D.n + 1), v i t * (1 / (q : ℝ)) ^ i ∧
          X.degN B 1 q t = ∑ i ∈ Finset.range (D.n + 1), d i t * (1 / (q : ℝ)) ^ i
end GroundTheory.Heights₂.Heights.LowerBoundFree


