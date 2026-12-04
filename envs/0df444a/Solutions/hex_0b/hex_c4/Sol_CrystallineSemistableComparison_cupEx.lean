-- Prove2me | solution 1 for CrystallineSemistableComparison.cupEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:40:41.673159+00:00
-- url     : https://prove2.me/submissions/39f2c579-aacd-4e56-9bf2-eaa5d41ad64f

import Mathlib
import Definitions.hex_e7.hex_0c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_IsCrystallineChernClassLimit
import Definitions.hex_68.hex_e8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_CupAbs
import Definitions.hex_1a.hex_5c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_OmCup
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_74.hex_c3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_LimitBilinearCup_LimOneEx
import Theorems.hex_9e.hex_ad.Thm_CrystallineSemistableComparison_CupAbs_bc_tmul
import Theorems.hex_98.hex_55.Thm_CrystallineSemistableComparison_CupAbs_limBil_apply
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open CategoryTheory TensorProduct
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
open PlusCup
namespace CrystallineSemistableComparison
theorem _root_.solution : CupEx := by
  intro l _ K r
  refine ⟨fun M i j => CupAbs.bc (Wc.K₀ l r.k) (limCup r M i j), fun M i j x y =>
    ⟨limCup r M i j x y, fun m => ?_, ?_⟩⟩
  · exact (CupAbs.limBil_apply _ _ x y m).trans (lev_eq r M i j m _ _)
  · exact CupAbs.bc_tmul _ _ _ _
end CrystallineSemistableComparison
