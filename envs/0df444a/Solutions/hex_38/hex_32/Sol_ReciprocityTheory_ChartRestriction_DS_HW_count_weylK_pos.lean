-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.count_weylK_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:25:12.668748+00:00
-- url     : https://prove2.me/submissions/2adc871e-73fa-417e-92e7-d18da669f1c9

import Definitions.hex_29.hex_68.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_KTypeIntDomStatement
import Definitions.hex_4a.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousRepresentations_DerivExistsAllPosStatement
import Definitions.hex_87.hex_e2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Finrank
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_a5.hex_80.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_TensRepB
import Definitions.hex_ca.hex_63.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_TensHW
import Definitions.hex_ab.hex_9c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_WeylPos
import Definitions.hex_4a.hex_04.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_CountNotTwoOfFinrankLeOne
import Theorems.hex_4a.hex_46.Thm_ReciprocityTheory_ChartRestriction_DS_HW_count_weylK_eq
import Theorems.hex_2d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_w_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
namespace ReciprocityTheory.ChartRestriction.DS.HW
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} {μ : Fin n → ℝ} (T : KType ε μ) :
    0 < weylK ε μ := by
  rw [← count_weylK_eq T]
  have : Nontrivial T.V := ⟨⟨T.w, 0, KType.w_ne_zero T⟩⟩
  exact_mod_cast Module.finrank_pos
end ReciprocityTheory.ChartRestriction.DS.HW
