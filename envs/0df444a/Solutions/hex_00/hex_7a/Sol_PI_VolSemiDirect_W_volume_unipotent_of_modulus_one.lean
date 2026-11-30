-- Prove2me | solution 1 for PI.VolSemiDirect.W.volume_unipotent_of_modulus_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:55:36.870128+00:00
-- url     : https://prove2.me/submissions/abda1e6a-a62f-42f1-8d98-6be905c474df

import Mathlib
import Definitions.hex_36.hex_54.Def_Formalism_PeriodIntegrals_VolSemiDirect
import Definitions.hex_52.hex_4a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_Assemble
import Definitions.hex_a7.hex_b9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_LocallyCompactAdelicUnitary
import Definitions.hex_ec.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_DiscAll
import Definitions.hex_88.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_StabilizerFixesFrameVector
import Definitions.hex_f0.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjStep
import Definitions.hex_a5.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ConjInvOfExists
import Definitions.hex_ff.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_VolumeUnipotentOfModulusOne
import Theorems.hex_3c.hex_97.Thm_PI_VolSemiDirect_W_Cj_conjStep_of
import Theorems.hex_5c.hex_d2.Thm_PI_VolSemiDirect_W_Lc_locally_compact_adelic_unitary
import Theorems.hex_8c.hex_3c.Thm_PI_VolSemiDirect_W_closed_subgroup_holds
import Theorems.hex_3a.hex_d7.Thm_PI_VolSemiDirect_W_discrete_adelic_unitary
import Theorems.hex_ef.hex_1b.Thm_PI_VolSemiDirect_W_normal_subgroup_holds
import Theorems.hex_79.hex_ad.Thm_PI_VolSemiDirect_W_projStep_of
import Theorems.hex_fb.hex_08.Thm_PI_VolSemiDirect_W_semiStep_of
import Theorems.hex_9b.hex_ed.Thm_PI_VolSemiDirect_W_volume_unipotent_of_adelic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.VolSemiDirect PI.VolSemiDirect.W
namespace PI.VolSemiDirect.W
theorem _root_.solution (hM : Cj.ModOne) (hC : PiCont) (hR : PiRat) : PI.VolSemiDirect.VolumeUnipotentAllCM :=
  volume_unipotent_of_adelic Lc.locally_compact_adelic_unitary discrete_adelic_unitary closed_subgroup_holds
    (semiStep_of Lc.locally_compact_adelic_unitary normal_subgroup_holds (projStep_of hC hR)) (Cj.conjStep_of hM)
end PI.VolSemiDirect.W
