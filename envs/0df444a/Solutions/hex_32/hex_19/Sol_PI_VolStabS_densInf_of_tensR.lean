-- Prove2me | solution 1 for PI.VolStabS.densInf_of_tensR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:47:08.79885+00:00
-- url     : https://prove2.me/submissions/5a9f2bba-1f12-44c3-aba4-2c45ceb7bf93

import Mathlib
import Definitions.hex_50.hex_05.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfFS
import Definitions.hex_61.hex_84.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfSS
import Theorems.hex_3b.hex_9b.Thm_PI_VolStabS_semisimpleTens_holds
import Theorems.hex_f7.hex_15.Thm_PI_VolStabS_densInf_of_ss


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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField
open scoped TensorProduct
namespace PI.VolStabS
theorem _root_.solution (h : TensR) : DensInf := densInf_of_ss h semisimpleTens_holds
end PI.VolStabS
