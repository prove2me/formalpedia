-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.I.fx_continuous_jac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:12:31.788775+00:00
-- url     : https://prove2.me/submissions/788c7221-ab5d-4493-ac42-1432c2783e22

import Definitions.hex_32.hex_8f.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_HoloClosedNeed
import Definitions.hex_83.hex_f9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_Imports
import Definitions.hex_2a.hex_47.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FixedA
import Theorems.hex_6b.hex_cc.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_differentiableOn_jac_chart
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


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
    (hz : IsLocalHomeomorph z) (g : Fin n → M → ℂ) (hg : ∀ i, Holo n z (g i)) :
    Continuous (jac n z g) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨e, hxe, hze⟩ := hz x
  have he : IsChart n z e := fun x' _ => by rw [hze]
  have h1 : ContinuousAt (fun y => jac n z g (e.symm y)) (e x) :=
    ((fx_differentiableOn_jac_chart n z g hg e he).continuousOn).continuousAt
      (e.open_target.mem_nhds (e.map_source hxe))
  have h2 : ContinuousAt (fun x' => jac n z g (e.symm (e x'))) x := h1.comp (e.continuousAt hxe)
  refine h2.congr ?_
  filter_upwards [e.open_source.mem_nhds hxe] with x' hx'
  rw [e.left_inv hx']
end ReciprocityTheory.L2DbarEstimates.I
