-- Prove2me | Definitions.hex_70.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsTopNPoly
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsTopNPoly
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T14:06:23.712991+00:00
-- url     : https://prove2.me/theorems/70919f74-dee5-5a92-bf69-0964b5d224e2
-- title:
--   Statements Top NPoly
-- statement:
--   Definitions and structural lemmas for Statements Top NPoly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsTopNPoly.lean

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
def TopNPoly.Statement : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E) (O Lt : Type) [CommRing O] [AddCommGroup Lt]
    [Module O Lt] (X : ComponentSetting D O Lt) (B : ℕ),
    IsIntersectionSystem II → ArLimExists X.H X.S B →
      ∃ c : ℕ → ℝ → ℝ, c 0 = arLimFun X.H X.S B ∧
        ∀ q : ℕ, 1 ≤ q → ∀ᶠ t in 𝓝[>] (0 : ℝ),
          X.topN B 1 q t = ∑ i ∈ Finset.range (D.n + 2), c i t * (1 / (q : ℝ)) ^ i
end GroundTheory.Heights₂.Heights.LowerBoundFree


