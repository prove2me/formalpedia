-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.torepSig_toMK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:23:12.502106+00:00
-- url     : https://prove2.me/submissions/7a6bb56f-fa10-434e-9b6a-9f188d37b838

import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d0.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousTorepK
import Theorems.hex_6e.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_HW_torepK_toMK
import Theorems.hex_58.hex_98.Thm_ReciprocityTheory_ChartRestriction_DS_HW_torepSig_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.HW
theorem _root_.solution {ε : Fin n → Bool} {Λ : Fin n → ℝ} (T : KType ε Λ) (k : KG ε) :
    torepSig T (toMK k) = T.op k := by
  rw [torepSig_of_mem T k.2, torepK_toMK]
end ReciprocityTheory.ChartRestriction.DS.HW
