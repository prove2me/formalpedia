-- Prove2me | Definitions.hex_0b.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StBoundedSectionTransfer
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StBoundedSectionTransfer
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T08:52:38.436304+00:00
-- url     : https://prove2.me/theorems/0b93560e-0f90-5ade-9ec1-e424b31b1e1e
-- title:
--   St Bounded Section Transfer
-- statement:
--   Definitions and structural lemmas for St Bounded Section Transfer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/StBoundedSectionTransfer.lean

import Mathlib
import Definitions.hex_73.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_ArithNMInhabitants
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
def BoundedSectionTransfer.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω Ω' : Type) [Field Ω] [Field Ω']
    (y : (Σ k, ι k) → Ω) (y' : (Σ k, ι k) → Ω') (d : ℕ) (A : Geo.HermLine ι) (τ : ℕ) (c : ℝ) (s' : Ω'),
    IsArithVar (mCoordIdeal y) d → mCoordIdeal y' = mCoordIdeal y →
    s' ∈ chartLat y' A.a τ → s' ≠ 0 → IsBoundedH (mCoordIdeal y') y' A τ c s' →
    ∃ s ∈ chartLat y A.a τ, s ≠ 0 ∧ IsBoundedH (mCoordIdeal y) y A τ c s
end
end GroundTheory.Heights₂.Heights.Targets


