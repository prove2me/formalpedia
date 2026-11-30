-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.szcTau_tau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:41:58.621981+00:00
-- url     : https://prove2.me/submissions/0ba6fa58-bead-4bb7-926f-cc3ace2cd84b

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
theorem _root_.solution (k r : ℕ) (i : Fin (2 * r + k + 1)) : szcTau k r (szcTau k r i) = i := by
  have := i.isLt
  by_cases h : i.val < r ∨ r + k < i.val
  · apply Fin.ext
    have h' : (szcTau k r i).val < r ∨ r + k < (szcTau k r i).val := by rw [szc_tau_pos h]; omega
    rw [szc_tau_pos h', szc_tau_pos h]
    omega
  · rw [szc_tau_neg h, szc_tau_neg h]
end ReciprocityTheory.ChartRestriction.DS
