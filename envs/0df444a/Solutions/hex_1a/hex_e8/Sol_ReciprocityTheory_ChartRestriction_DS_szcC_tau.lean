-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.szcC_tau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:42:13.196047+00:00
-- url     : https://prove2.me/submissions/dcf36b78-4dc5-4afb-aa2f-e0786a56d239

import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_45.hex_94.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigZeroCayleyA
import Theorems.hex_d0.hex_41.Thm_ReciprocityTheory_ChartRestriction_DS_szc_tau_pos
import Theorems.hex_50.hex_1a.Thm_ReciprocityTheory_ChartRestriction_DS_szc_tau_neg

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
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (k r : ℕ) (i : Fin (2 * r + k + 1)) :
    szcC k r (szcTau k r i) = if i.val < r then -szcS else if r + k < i.val then szcS else 1 := by
  have := i.isLt
  by_cases h : i.val < r ∨ r + k < i.val
  · unfold szcC; rw [szc_tau_pos h]; split_ifs <;> first | rfl | omega
  · rw [szc_tau_neg h]; unfold szcC; split_ifs <;> first | rfl | omega
end ReciprocityTheory.ChartRestriction.DS
