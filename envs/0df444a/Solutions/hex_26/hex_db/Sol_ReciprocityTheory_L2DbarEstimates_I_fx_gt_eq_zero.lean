-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.I.fx_gt_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:34:54.284774+00:00
-- url     : https://prove2.me/submissions/d5833496-bc78-4d30-8040-23f3f94eeea4

import Definitions.hex_32.hex_8f.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_HoloClosedNeed
import Definitions.hex_83.hex_f9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_Imports
import Definitions.hex_2a.hex_47.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FixedA
import Theorems.hex_7f.hex_97.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_gt_eq_toFinset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.I
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal ContDiff
noncomputable section
namespace ReciprocityTheory.L2DbarEstimates.I
theorem _root_.solution {M : Type*} [TopologicalSpace M] (n : ℕ) (z : M → V n)
    (g : Fin n → M → ℂ) (c : M → ℂ) (W : M → Set M) (hS : (zeroSet n g).Finite) (x : M)
    (hx : x ∉ ⋃ q ∈ zeroSet n g, closure (W q)) : gt n z g c W x = 0 := by
  rw [fx_gt_eq_toFinset n z g c W hS x]
  refine Finset.sum_eq_zero fun q hq => ?_
  have hq' : q ∈ zeroSet n g := (Set.Finite.mem_toFinset hS).mp hq
  apply Set.indicator_of_notMem
  intro hxq
  exact hx (Set.mem_iUnion₂.mpr ⟨q, hq', subset_closure hxq⟩)
end ReciprocityTheory.L2DbarEstimates.I
