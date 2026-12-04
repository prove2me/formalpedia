-- Prove2me | solution 1 for CrystallineSemistableComparison.D.inWm_rtW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:30:49.855341+00:00
-- url     : https://prove2.me/submissions/5fd089d1-0865-4841-85a8-cced3022ae2d

import Mathlib
import Definitions.hex_f6.hex_fa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_DesAcrZero
import Definitions.hex_1e.hex_88.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ForD
import Definitions.hex_8f.hex_7e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_InWmTeichmullerSubOne
import Theorems.hex_f1.hex_f7.Thm_CrystallineSemistableComparison_D_not_isUnit_pFlat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.D
variable (l : ℕ) [Fact l.Prime]
namespace CrystallineSemistableComparison.D
theorem _root_.solution (k : ℕ) : InWm l (rtW l k) := by
  intro i hi
  cases i with
  | zero =>
    rw [rtW, WittVector.teichmuller_coeff_zero] at hi
    have := hi.map (iterateFrobeniusEquiv (Ob l) l k)
    rw [rt, RingEquiv.apply_symm_apply] at this
    exact not_isUnit_pFlat l this
  | succ i =>
    rw [rtW, WittVector.teichmuller_coeff_pos l _ _ (Nat.succ_pos i)] at hi
    exact not_isUnit_pFlat l (isUnit_of_dvd_unit (dvd_zero _) hi)
end CrystallineSemistableComparison.D
