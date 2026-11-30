-- Prove2me | Definitions.hex_87.hex_9c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveEmbedOrbit
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveEmbedOrbit
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:47:34.212787+00:00
-- url     : https://prove2.me/theorems/879cbc4f-65ac-5714-acfe-dd73d83f1ec8
-- title:
--   Statements Curve Embed Orbit
-- statement:
--   Definitions and structural lemmas for Statements Curve Embed Orbit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsCurveEmbedOrbit.lean

import Mathlib
import Definitions.hex_ce.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveBoxCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
def CurveEmbedOrbit.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (R : Finset ((Σ k, ι k) → ℂ)),
    IsArithVar (mCoordIdeal y) 1 → Birational y →
    (∀ t ∈ R, t ∈ mcPts (mCoordIdeal y)) → (∀ z ∈ mcPts (mCoordIdeal y), ∃! t, t ∈ R ∧ SameOrbit z t) →
    ∃ e : R ≃ (Ω →+* ℂ), ∀ t : R, SameOrbit (t : (Σ k, ι k) → ℂ) (fun p => e t (y p))
end GroundTheory.Heights₂.Heights.Targets


