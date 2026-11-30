-- Prove2me | solution 1 for PI.VolStabS.dualHV_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:25:50.943064+00:00
-- url     : https://prove2.me/submissions/48a15523-6281-47ca-bb1d-4f832efb871f

import Mathlib
import Definitions.hex_50.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_SdUniq
import Definitions.hex_b5.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_PosNear
import Definitions.hex_3f.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TensAll
import Definitions.hex_0e.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_SdDual
import Theorems.hex_12.hex_1f.Thm_PI_VolStabS_SdDualW_dualAt_H
import Theorems.hex_1e.hex_81.Thm_PI_VolStabS_sigma_invol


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
theorem _root_.solution : DualHV := by
  intro F E _ _ _ _ _ σ hCM M J hJ h1 h2 a h3 h4 X0 hT hdet v
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [hCM.2.2.1]; norm_num)
  exact SdDualW.dualAt_H v (Module.finBasis F E) σ (sigma_invol σ hCM.2.2.2) a
end PI.VolStabS
