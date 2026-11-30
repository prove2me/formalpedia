-- Prove2me | solution 1 for PI.VolStabS.sdUniq_of_H
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:46:22.815233+00:00
-- url     : https://prove2.me/submissions/278a2031-3568-48d0-81a5-a13f6dfe392a

import Mathlib
import Definitions.hex_50.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_SdUniq
import Definitions.hex_b5.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_PosNear
import Definitions.hex_3f.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TensAll
import Definitions.hex_0e.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_SdDual
import Theorems.hex_a3.hex_6b.Thm_PI_VolStabS_dualLatV_of
import Theorems.hex_80.hex_44.Thm_PI_VolStabS_sdUniq_of_dual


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
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PI.AdicCompletionValuation
  PI.VolFromSW SdUniqW
namespace PI.VolStabS
theorem _root_.solution (hI : SdTestInf) (hH : DualHV) : SdUniq :=
  sdUniq_of_dual hI (dualLatV_of hH)
end PI.VolStabS
