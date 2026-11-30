-- Prove2me | Definitions.hex_97.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockMetric
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockMetric
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T08:30:47.762498+00:00
-- url     : https://prove2.me/theorems/9701bfd7-419a-5c7d-aafa-15ea3d05b197
-- title:
--   Statements Power Block Metric
-- statement:
--   Definitions and structural lemmas for Statements Power Block Metric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsPowerBlockMetric.lean

import Mathlib
import Definitions.hex_f3.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
def PowerBlockMetric.Statement : Prop :=
  ∀ (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (A : HermLine ι) (P0 : Ideal (MRing ι)) (m N : ℕ) (v : Fin N → Ω),
    P0 ≤ mCoordIdeal y → IsSemipositiveRel P0 (mCoordIdeal y) A → IsConjInvariantH A →
    (∀ j, v j ∈ chartLat y A.a m) → KH.GeneratesOn y (fun k => (m : ℤ) * A.a k) v →
    ∃ (B : HermLine (addIdx ι N)) (P0' : Ideal (MRing (addIdx ι N))),
      B.a = unitDeg (none : Option K) ∧ IsConjInvariantH B ∧ P0' ≤ mCoordIdeal (addBlock y v) ∧
      IsSemipositiveRel P0' (mCoordIdeal (addBlock y v)) B ∧
      ∀ z ∈ mcPts (mCoordIdeal (addBlock y v)), ∀ j : Fin N,
        secNormAt y A m (v j) (basePart₂ z) * B.h z = ‖z ⟨none, j⟩‖
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


