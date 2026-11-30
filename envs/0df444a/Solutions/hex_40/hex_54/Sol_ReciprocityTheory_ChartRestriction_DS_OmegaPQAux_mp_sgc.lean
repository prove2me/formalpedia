-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.OmegaPQAux.mp_sgc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:25:29.251269+00:00
-- url     : https://prove2.me/submissions/a0e6eee6-94ef-4f55-b8ec-80b25baaf973

import Definitions.hex_40.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_DensOn
import Definitions.hex_81.hex_8d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaPQA
import Theorems.hex_e6.hex_05.Thm_ReciprocityTheory_ChartRestriction_DS_OmegaPQAux_mp_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.OmegaPQAux
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.OmegaPQAux
theorem _root_.solution {ε : Fin n → Bool} (q : Qp ε) : MeasurePreserving (sgc q) volume volume := by
  cases q with
  | inl k => exact (LinearIsometryEquiv.neg ℝ (E := ℂ)).measurePreserving.comp mp_conj
  | inr p => exact mp_conj
end ReciprocityTheory.ChartRestriction.DS.OmegaPQAux
