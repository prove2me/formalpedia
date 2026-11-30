-- Prove2me | solution 1 for PI.VolStabS.nuNeZero_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:46:17.713416+00:00
-- url     : https://prove2.me/submissions/2fb06e7a-efb6-475e-a07f-fb226d689fa8

import Mathlib
import Definitions.hex_04.hex_c0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_NuNeFin
import Definitions.hex_c5.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExFDStabFin
import Definitions.hex_c6.hex_25.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_HformSmulRight
import Definitions.hex_70.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_UnimodStab
import Definitions.hex_bd.hex_d0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoMeas
import Definitions.hex_52.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoClose
import Definitions.hex_b5.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_PosNear
import Definitions.hex_3c.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_NuNeDone
import Theorems.hex_69.hex_87.Thm_PI_VolStabS_exFDStab_holds
import Theorems.hex_d1.hex_92.Thm_PI_VolStabS_invInv_holds
import Theorems.hex_c5.hex_e5.Thm_PI_VolStabS_measGrp_holds
import Theorems.hex_7f.hex_c6.Thm_PI_VolStabS_measOrb_holds
import Theorems.hex_66.hex_40.Thm_PI_VolStabS_nuNeZero_of_route
import Theorems.hex_95.hex_df.Thm_PI_VolStabS_testNear_holds
import Theorems.hex_37.hex_97.Thm_PI_VolStabS_witt_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.VolStabS
namespace PI.VolStabS
theorem _root_.solution (hLam : LamEx) (hFV : FinVolStab) (hIS : InvStab) (hAC : AdmCpt) (hS : SWeqOm) :
    NuNeZero :=
  nuNeZero_of_route hLam hFV hIS hAC exFDStab_holds hS witt_holds invInv_holds measOrb_holds
    measGrp_holds testNear_holds
end PI.VolStabS
