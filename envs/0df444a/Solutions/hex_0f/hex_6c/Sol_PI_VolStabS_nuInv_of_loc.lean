-- Prove2me | solution 1 for PI.VolStabS.nuInv_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:36:35.765083+00:00
-- url     : https://prove2.me/submissions/750cd32b-30de-4c91-bb95-22f3760c6c87

import Mathlib
import Definitions.hex_63.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_NuInvSt
import Definitions.hex_bd.hex_d0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoMeas
import Definitions.hex_4a.hex_d0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_NuInvLoc
import Theorems.hex_99.hex_a9.Thm_PI_VolStabS_omInv_of
import Theorems.hex_6f.hex_ff.Thm_PI_VolStabS_nuInv_of
import Theorems.hex_c4.hex_f5.Thm_PI_VolStabS_omUniq_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW
open scoped TensorProduct ENNReal
namespace PI.VolStabS
theorem _root_.solution (hG : GramPres) (hP : PullLoc) (hD : DetAdm) : NuInv :=
  nuInv_of (omUniq_of hD) (omInv_of hG hP)
end PI.VolStabS
