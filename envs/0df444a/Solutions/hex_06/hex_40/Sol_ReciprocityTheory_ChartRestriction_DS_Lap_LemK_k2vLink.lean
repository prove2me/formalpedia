-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.k2vLink
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:46:41.84295+00:00
-- url     : https://prove2.me/submissions/7cd855a7-8ee1-4715-8da8-5e23d2cbf952

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_19.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TransferStatement
import Definitions.hex_e7.hex_63.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_PsiDatum
import Definitions.hex_86.hex_36.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_RightHolPowerDetDiag
import Theorems.hex_dd.hex_f5.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_k2vLink_of
import Theorems.hex_9d.hex_95.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_psiDatum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution (n : ℕ) : LowestKTypeLink n :=
  k2vLink_of psiDatum n
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
