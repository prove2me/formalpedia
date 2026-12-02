-- Prove2me | solution 2 for ReciprocityTheory.L2DbarEstimates.F.EulerCharacteristicLength.chiF_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:36:36.159616+00:00
-- url     : https://prove2.me/submissions/4fbb39b9-ae3b-48c4-9cad-42a44f465584

import Definitions.hex_4d.hex_e2.Def_ReciprocityTheory_L2DbarEstimates_Localization_UnweightBackStatement
import Definitions.hex_a1.hex_c6.Def_ReciprocityTheory_L2DbarEstimates_Localization_PrimZeroOfNonpos
import Theorems.hex_b5.hex_12.Thm_ReciprocityTheory_L2DbarEstimates_F_EulerCharacteristicLength_Fs_contDiff
import Theorems.hex_0b.hex_cb.Thm_ReciprocityTheory_L2DbarEstimates_F_EulerCharacteristicLength_chiF_eventuallyEq
import Theorems.hex_53.hex_31.Thm_ReciprocityTheory_L2DbarEstimates_F_EulerCharacteristicLength_exists_m

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.F
open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace ComplexConjugate ContDiff
noncomputable section
open ReciprocityTheory.L2DbarEstimates.F.EulerCharacteristicLength
namespace ReciprocityTheory.L2DbarEstimates.F.EulerCharacteristicLength
theorem _root_.solution (c : ℕ → ℝ) (a : ℝ) : ContDiff ℝ ∞ (chiF c a) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  obtain ⟨m, hm⟩ := exists_m a t
  exact (Fs_contDiff c a m).contDiffAt.congr_of_eventuallyEq (chiF_eventuallyEq hm)
end ReciprocityTheory.L2DbarEstimates.F.EulerCharacteristicLength
