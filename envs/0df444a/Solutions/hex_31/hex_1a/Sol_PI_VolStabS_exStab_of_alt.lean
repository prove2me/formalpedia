-- Prove2me | solution 1 for PI.VolStabS.exStab_of_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:46:14.881477+00:00
-- url     : https://prove2.me/submissions/e31fdce3-df2b-4146-9ee6-56548da62b54

import Definitions.hex_0a.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExStabSt
import Definitions.hex_0f.hex_df.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExStabTop
import Theorems.hex_65.hex_ec.Thm_PI_VolStabS_stabClosed_holds
import Theorems.hex_97.hex_c8.Thm_PI_VolStabS_secCtblG_of
import Theorems.hex_d1.hex_06.Thm_PI_VolStabS_orbEmb_of
import Theorems.hex_64.hex_c3.Thm_PI_VolStabS_exStab_of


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
theorem _root_.solution (hW : SecCtblW) (hP : LCSCPolish) (hO : OrbTup) (hH : StabUni) (hI : NuInv)
    (hF : NuFin) (hN : NuNeZero) (hU : Unimod) : ExStab :=
  exStab_of (secCtblG_of hW) hO stabClosed_holds hH hI hF hN (orbEmb_of hW hP) hU
end PI.VolStabS
