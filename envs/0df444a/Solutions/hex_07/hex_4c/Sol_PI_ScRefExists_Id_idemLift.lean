-- Prove2me | solution 1 for PI.ScRefExists.Id.idemLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:14:15.937382+00:00
-- url     : https://prove2.me/submissions/a68772ae-e5ed-46d9-ac96-421046e31a36

import Mathlib
import Definitions.hex_77.hex_db.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_IdemLoc
import Definitions.hex_f9.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_IdemAd
import Definitions.hex_74.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_IdemTen
import Definitions.hex_3a.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_IdemMain
import Theorems.hex_98.hex_9d.Thm_PI_ScRefExists_Id_adOfLoc
import Theorems.hex_d7.hex_16.Thm_PI_ScRefExists_Id_fixInt
import Theorems.hex_42.hex_b1.Thm_PI_ScRefExists_Id_idemLift_of_steps
import Theorems.hex_78.hex_4a.Thm_PI_ScRefExists_Id_locIdem
import Theorems.hex_77.hex_a8.Thm_PI_ScRefExists_Id_tenStep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.ScRefExists PI.ScRefExists.Id
namespace PI.ScRefExists.Id
theorem _root_.solution : PI.ScRefExists.Sk.IdemLift :=
  idemLift_of_steps locIdem adOfLoc fixInt tenStep
end PI.ScRefExists.Id
