-- Prove2me | Definitions.hex_32.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_Counterexample_StatementsMuMetric
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_Counterexample_StatementsMuMetric
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T11:47:45.59749+00:00
-- url     : https://prove2.me/theorems/3255cdcc-977d-53db-90c6-f82f92ffd211
-- title:
--   Statements Mu Metric
-- statement:
--   Definitions and structural lemmas for Statements Mu Metric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/Counterexample/StatementsMuMetric.lean

import Mathlib
import Definitions.hex_8c.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_Counterexample_Objects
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
open ReciprocityTheory.ChartRestriction.G.Geo Line
def MuMetricLine.Statement : Prop :=
  ∀ (II : IntersectionSystem)
    (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2])
    (c : ℝ) (hc : 0 < c) (z : (Σ _ : Unit, Fin 2) → ℂ), (∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) →
      muMetric (lineHodgeScaled II hII c hc) z = Real.sqrt c
end GroundTheory.Heights₂.Heights.LowerBoundFree


