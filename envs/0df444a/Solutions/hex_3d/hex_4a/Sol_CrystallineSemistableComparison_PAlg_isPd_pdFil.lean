-- Prove2me | solution 1 for CrystallineSemistableComparison.PAlg.isPd_pdFil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:32:38.057676+00:00
-- url     : https://prove2.me/submissions/084246ae-220e-47ba-b04a-8f8493680664

import Mathlib
import Definitions.hex_c8.hex_b3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationSquareOfValuationMod
import Definitions.hex_80.hex_67.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_FiltrationSpanDividedPowers
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
import Theorems.hex_7a.hex_53.Thm_CrystallineSemistableComparison_RL_pd_ex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable (A : PAlg l)
namespace CrystallineSemistableComparison.PAlg
theorem _root_.solution (n : ℕ) : R.IsPd (A.mkAcr n) (A.Fil0 1) (A.pdFil n) := (RL.pd_ex A n).1.choose_spec
end CrystallineSemistableComparison.PAlg
