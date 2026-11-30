-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.GMon.update_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:27:54.057825+00:00
-- url     : https://prove2.me/submissions/445314da-a3f8-453b-bfff-9611d98e1efb

import Mathlib
import Definitions.hex_1f.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRiemannExtensionAnalytic
import Definitions.hex_e5.hex_55.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_GMonomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.UnitarySelfGeneration
open Metric Filter Topology Set
open PositivityTheory.UnitarySelfGeneration.GMon
variable {e : ℕ}
namespace PositivityTheory.UnitarySelfGeneration.GMon
theorem _root_.solution {r : ℝ} {z : Fin e → ℂ} (hz : z ∈ ball (0 : Fin e → ℂ) r) (i : Fin e) {t : ℂ}
    (ht : ‖t‖ < r) : Function.update z i t ∈ ball (0 : Fin e → ℂ) r := by
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) ht
  rw [mem_ball_zero_iff, pi_norm_lt_iff hr] at hz ⊢
  intro j
  by_cases h : j = i
  · subst h; simpa using ht
  · simpa [Function.update_of_ne h] using hz j
end PositivityTheory.UnitarySelfGeneration.GMon
