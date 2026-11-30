-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.isDer_sgE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:26:29.270844+00:00
-- url     : https://prove2.me/submissions/f66e7381-8b34-45e3-aa33-3a721e4b8e9e

import Definitions.hex_de.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AlgebraMapInvFf
import Definitions.hex_7b.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_HasDerivAtInvExpCurveEntry
import Definitions.hex_ec.hex_d5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_FfExpWedgeHasDeriv
import Theorems.hex_01.hex_31.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_isDer_zero
import Theorems.hex_94.hex_d8.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_isDer_neg
import Theorems.hex_0d.hex_d6.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_isDer_sum
import Theorems.hex_54.hex_9d.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_isDer_cpV_cmV
import Theorems.hex_4a.hex_8a.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_cmFock_eq_cmV
import Theorems.hex_95.hex_fd.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_cpFock_eq_cpV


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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution (a b : Fin n) : IsDer (sgE ε (cpFock (n := n)) cmFock a b) (Lab ε a b) := by
  unfold sgE Lab
  split_ifs
  · exact isDer_sum _ fun x _ => by rw [cpFock_eq_cpV, cmFock_eq_cmV]; exact isDer_cpV_cmV _ _
  · exact isDer_neg (isDer_sum _ fun i _ => by rw [cpFock_eq_cpV, cmFock_eq_cmV]; exact isDer_cpV_cmV _ _)
  · exact isDer_zero
end ReciprocityTheory.ChartRestriction.DS.TRGap
