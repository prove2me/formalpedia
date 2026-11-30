-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.gradT_cpcm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:50:57.921086+00:00
-- url     : https://prove2.me/submissions/b2cba6d5-9632-44b3-92b4-2ac63b4d3202

import Definitions.hex_7c.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TraceIntegralRestrict
import Definitions.hex_23.hex_48.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_InvoluteExteriorPower
import Theorems.hex_f5.hex_30.Thm_ReciprocityTheory_ChartRestriction_DS_gradT_cmT
import Theorems.hex_9e.hex_f5.Thm_ReciprocityTheory_ChartRestriction_DS_gradT_cpT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool} {N : Type*} [AddCommGroup N] [Module ℂ N]
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution (i a j b : Fin n) :
    gradT (N := N) * (cpT i a * cmT j b) = cpT i a * cmT j b * gradT := by
  rw [← mul_assoc, gradT_cpT, neg_mul, mul_assoc, gradT_cmT, mul_neg, neg_neg, mul_assoc]
end ReciprocityTheory.ChartRestriction.DS.TRGap
