-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.brIdxSum_nonpos_of_cdom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T14:33:55.095517+00:00
-- url     : https://prove2.me/submissions/9c75e2e7-da82-4009-91cb-935d03dc2dde

import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
import Definitions.hex_d3.hex_30.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_IteratedDerivOrbit
import Definitions.hex_99.hex_ee.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_InKRealSmul
import Definitions.hex_94.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Bridge
import Theorems.hex_6e.hex_b3.Thm_ReciprocityTheory_ChartRestriction_DS_brIdxSum_cdom_sum
import Theorems.hex_2b.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_br_cdom_term_nonpos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} {μ Λ : Fin n → ℝ} (h : Formalism.MainNotions.S.CDom ε μ Λ) :
    brIdxSum (Λ - μ) ≤ 0 := by
  unfold Formalism.MainNotions.S.CDom at h
  obtain ⟨c, hc, hΛ⟩ := h
  rw [hΛ, brIdxSum_cdom_sum ε c hc]
  exact Finset.sum_nonpos fun a _ => Finset.sum_nonpos fun b _ => br_cdom_term_nonpos ε c hc a b
end ReciprocityTheory.ChartRestriction.DS
