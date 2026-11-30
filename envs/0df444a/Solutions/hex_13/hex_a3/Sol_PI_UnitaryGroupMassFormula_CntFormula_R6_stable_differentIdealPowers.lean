-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.R6.stable_differentIdealPowers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:00:40.811842+00:00
-- url     : https://prove2.me/submissions/457068b2-cc7a-41ab-9a81-b5f9d09f0b6f

import Mathlib
import Definitions.hex_7b.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentIdealPowers
import Definitions.hex_20.hex_ce.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentIdealPowersNeZero
import Theorems.hex_88.hex_b5.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_sStable_one
import Theorems.hex_7b.hex_6f.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_sStable_zpow
import Theorems.hex_c8.hex_e8.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_sStable_ddS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.R6
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.CntFormula.R6
theorem _root_.solution (D : Formalism.BasicNotions.D7) (i : Fin (D.R.rS + 1)) : SStable (differentIdealPowers D i) := by
  induction i using Fin.lastCases with
  | last => unfold differentIdealPowers; rw [Fin.snoc_last]; exact sStable_one
  | cast a => unfold differentIdealPowers; rw [Fin.snoc_castSucc]; exact sStable_zpow (sStable_ddS D) _
end PI.UnitaryGroupMassFormula.CntFormula.R6
