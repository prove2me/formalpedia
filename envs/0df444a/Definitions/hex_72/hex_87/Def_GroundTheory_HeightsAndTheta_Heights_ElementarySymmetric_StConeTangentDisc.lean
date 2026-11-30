-- Prove2me | Definitions.hex_72.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StConeTangentDisc
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StConeTangentDisc
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T15:08:55.090017+00:00
-- url     : https://prove2.me/theorems/72878eb4-2c46-4acc-878d-b12ea0ed6bbe
-- title:
--   St Cone Tangent Disc
-- statement:
--   Definitions and structural lemmas for St Cone Tangent Disc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/StConeTangentDisc.lean

import Mathlib
import Definitions.hex_85.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StNbarLeviChartReg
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree Filter Topology
def ConeTangentDisc.Statement : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E),
    ∀ z ∈ mcPts (mCoordIdeal D.y), ∀ w, IsConeTangent (Int.castRingHom ℂ) (mCoordIdeal D.y) z w →
      ∃ γ : ℂ → (Σ k, ι k) → ℂ, γ 0 = z ∧ HasDerivAt γ w 0 ∧ AnalyticAt ℂ γ 0 ∧
        ∀ᶠ s in 𝓝 (0 : ℂ), γ s ∈ mcPts (mCoordIdeal D.y)
end GroundTheory.Heights₂.Heights.NineStatements


