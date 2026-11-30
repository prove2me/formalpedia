-- Prove2me | solution 1 for MainStatements.WeightKernel.PClosedGraph.norm_tsum_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:32:55.953712+00:00
-- url     : https://prove2.me/submissions/ee5aed50-b6da-4241-a50f-bb9337cb6066

import Definitions.hex_a5.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ClosedGraph
import Mathlib
import Definitions.hex_56.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_PClosedGraph
import Theorems.hex_75.hex_6c.Thm_MainStatements_WeightKernel_PClosedGraph_summable_norm_lp
import Theorems.hex_14.hex_6f.Thm_MainStatements_WeightKernel_PClosedGraph_norm_lp_eq
import Theorems.hex_ee.hex_9e.Thm_MainStatements_WeightKernel_PClosedGraph_summable_mul
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology
noncomputable section
open MainStatements MainStatements.WeightKernel MainStatements.WeightKernel.PClosedGraph
variable {Ω I : Type} [MeasurableSpace Ω] {m : Measure Ω} {u : I → Ω → ℂ}
namespace MainStatements.WeightKernel.PClosedGraph
theorem _root_.solution {x : Ω} {M : ℝ} (hM : ∀ i, ‖u i x‖ ≤ M) (a : lp (fun _ : I => ℂ) 1) :
    ‖∑' i, a i * u i x‖ ≤ ‖a‖ * M := by
  have ha := summable_norm_lp a
  have hs := summable_mul hM a ha
  calc ‖∑' i, a i * u i x‖ ≤ ∑' i, ‖a i * u i x‖ := norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' i, ‖a i‖ * M := by
        refine Summable.tsum_le_tsum (fun i => ?_) hs.norm (ha.mul_right M)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hM i) (norm_nonneg _)
    _ = ‖a‖ * M := by rw [tsum_mul_right, norm_lp_eq]
end MainStatements.WeightKernel.PClosedGraph
