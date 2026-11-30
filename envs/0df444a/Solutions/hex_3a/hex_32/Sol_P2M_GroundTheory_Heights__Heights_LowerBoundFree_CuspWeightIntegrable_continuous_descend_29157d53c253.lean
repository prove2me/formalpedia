-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_CuspWeightIntegrable_continuous_descend_29157d53c253
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:25:56.709934+00:00
-- url     : https://prove2.me/submissions/1279fc7a-f6e2-4cd9-80b8-78aeb9d1225a

import Mathlib
import Definitions.hex_7a.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsTpCuspIntegrable
import Definitions.hex_ca.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsModelLogIntegrable
import Definitions.hex_07.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsBoundaryNull
import Definitions.hex_77.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_GlueCharts
import Definitions.hex_c5.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTpCuspIntegrable
import Theorems.hex_35.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_CuspWeightIntegrable_continuousAt_logRatio_49e81522b990
import Theorems.hex_01.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_CuspWeightIntegrable_logRatio_torusSmul_52f819c3aa16
import Theorems.hex_28.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_CuspWeightIntegrable_descend_proj_1e63a0bdd083
import Theorems.hex_be.hex_09.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_CuspWeightIntegrable_continuousAt_of_holoOn_2394fa4536ee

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open ReciprocityTheory.AnForm.M (FinHolAtlas)
open GroundTheory.Heights₂.Heights.LowerBoundFree.CuspWeightIntegrable
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P : Ideal (MRing ι)} {d : ℕ}
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.CuspWeightIntegrable
theorem _root_.solution (M : CxModel P d) {A A' : HermLine ι} (hA : IsSmoothHerm A)
    (hA' : IsSmoothHerm A') (ha : A.a = A'.a) : Continuous (descend M (logRatio A A')) := by
  have hv : ∀ c : K → ℂ, (∀ k, c k ≠ 0) → ∀ z ∈ mcPts P,
      logRatio A A' (torusSmul c z) = logRatio A A' z := fun c hc z hz => logRatio_torusSmul ha c hc hz.1
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨U, hU, hxU, s, hs, hholo⟩ := M.sections x
  have hsc : ContinuousAt s x := continuousAt_pi.2 fun p => continuousAt_of_holoOn (hholo p) hxU
  have h : ContinuousAt (logRatio A A' ∘ s) x := (continuousAt_logRatio hA hA' (hs x hxU).1.1).comp hsc
  refine h.congr ?_
  filter_upwards [hU.mem_nhds hxU] with y hy
  have h' := descend_proj M hv (hs y hy).1
  rw [(hs y hy).2] at h'
  exact h'.symm
end GroundTheory.Heights₂.Heights.LowerBoundFree.CuspWeightIntegrable
