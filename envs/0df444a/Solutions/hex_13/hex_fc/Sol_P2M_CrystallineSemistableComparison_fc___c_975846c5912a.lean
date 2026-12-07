-- Prove2me | solution 1 for P2M_CrystallineSemistableComparison_fc___c_975846c5912a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:31:37.458489+00:00
-- url     : https://prove2.me/submissions/ef2c96a0-2cad-4749-8a46-f49942ae9985

import Mathlib
import Definitions.hex_aa.hex_a9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_StmtPhi
import Definitions.hex_f5.hex_d3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_CrBase
import Definitions.hex_47.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_FixedBaseSurjectivity_Imports
import Definitions.hex_aa.hex_83.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TiltSectionUnits_FcIsUnitSub
import Theorems.hex_e5.hex_13.Thm_P2M_Formalism_Per6_Loc2_lift_mk__727f58f5637a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Formalism.Per6 GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime]
namespace CrystallineSemistableComparison
theorem _root_.solution (a : ACris.ACris ℂ_[l] l) : period_ring_base.ι l (cB l a) = iC l a := Loc2.lift_mk₀ _ _ _ a
end CrystallineSemistableComparison
