-- Prove2me | solution 1 for PI.FockOneDegW.Swap.rename_fockAct2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T08:01:28.561058+00:00
-- url     : https://prove2.me/submissions/adf027a6-0ba4-4c0d-b81d-d945ffc0b7f8

import Definitions.hex_2f.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockDegreeOne_OneDegOfHalves
import Definitions.hex_81.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockDegreeOne_OmEDiagMonomial
import Definitions.hex_0f.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockDegreeOne_KroneckerOneRightSwap
import Theorems.hex_dd.hex_e8.Thm_PI_FockOneDegW_Swap_rename_omAct
import Theorems.hex_eb.hex_71.Thm_PI_FockOneDegW_Swap_kronecker_one_right_swap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix FockH1Action MvPolynomial
open PI PI.FockOneDegW PI.FockOneDegW.Swap
open PI.FockOneDegW PI.FockOneDegW.Diag
variable {p q r s : ℕ}
namespace PI.FockOneDegW.Swap
theorem _root_.solution (Y : Mat r s) (P : Pol p q r s) :
    rename (sw p q r s) (fockAct2 p q r s Y P) = fockAct1 r s p q Y (rename (sw p q r s) P) := by
  simp only [fockAct1, fockAct2, LinearMap.comp_apply]
  rw [rename_omAct, kronecker_one_right_swap]
end PI.FockOneDegW.Swap
