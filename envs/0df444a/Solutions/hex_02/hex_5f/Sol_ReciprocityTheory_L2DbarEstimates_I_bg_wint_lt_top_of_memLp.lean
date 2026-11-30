-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.I.bg_wint_lt_top_of_memLp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:50:11.941806+00:00
-- url     : https://prove2.me/submissions/3bc21888-e926-4aaf-a53b-bf3bff1039c4

import Definitions.hex_32.hex_8f.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_HoloClosedNeed
import Definitions.hex_05.hex_52.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_ChartSymmEventuallyEq
import Definitions.hex_76.hex_66.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_Bergman
import Theorems.hex_a6.hex_15.Thm_ReciprocityTheory_L2DbarEstimates_I_bg_eLpNorm_two_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.I
open MeasureTheory Metric Filter Topology
open scoped ENNReal ContDiff NNReal
noncomputable section
variable {M : Type u} [TopologicalSpace M] [MeasurableSpace M]
namespace ReciprocityTheory.L2DbarEstimates.I
theorem _root_.solution (n : ℕ) (z : M → V n) (ps : M → ℝ) (hps : Measurable ps) (f : M → ℂ)
    (hf : MemLp f 2 (bgMeas n z ps)) : wint n z f ps < ⊤ := by
  have h := hf.2
  rw [bg_eLpNorm_two_eq n z ps hps f] at h
  exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 h
end ReciprocityTheory.L2DbarEstimates.I
