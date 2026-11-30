-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LCfRel.circle_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:27:21.584107+00:00
-- url     : https://prove2.me/submissions/7eafcc15-b175-411a-bbda-7815e69d244f

import Mathlib
import Definitions.hex_2f.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LCfRelA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Metric Complex
open scoped Topology NNReal ENNReal Real
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LCfRel
namespace PositivityTheory.Rg.Rsw.L.LCfRel
theorem _root_.solution {ι : Type*} (s : Finset ι) (a : ι → ℂ) (g : ι → ℂ → ℂ) (c : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hg : ∀ i ∈ s, ContinuousOn (g i) (sphere c R)) :
    (∮ z in C(c, R), ∑ i ∈ s, a i * g i z) = ∑ i ∈ s, a i * ∮ z in C(c, R), g i z := by
  have hc : ∀ i ∈ s, Continuous fun θ => deriv (circleMap c R) θ • (a i * g i (circleMap c R θ)) := fun i hi => by
    simp only [deriv_circleMap]
    exact ((continuous_circleMap 0 R).mul continuous_const).smul (continuous_const.mul
      ((hg i hi).comp_continuous (continuous_circleMap c R) fun θ => circleMap_mem_sphere c hR θ))
  simp only [circleIntegral, Finset.smul_sum]
  rw [intervalIntegral.integral_finsetSum fun i hi => (hc i hi).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  congr 1; ext θ; simp only [smul_eq_mul]; ring
end PositivityTheory.Rg.Rsw.L.LCfRel
