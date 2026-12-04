-- Prove2me | solution 1 for PI.OmLocU.SdB.condAllF_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:13:33.647637+00:00
-- url     : https://prove2.me/submissions/400d46cb-f462-434a-9402-d10686a83c39

import Mathlib
import Definitions.hex_9d.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_CondAllPf
import Definitions.hex_41.hex_25.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_SdVolWOfCond
import Definitions.hex_42.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_SdVolHOfPerf
import Theorems.hex_bb.hex_90.Thm_Formalism_L2_SG_Pf_conductor_inverse_different


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.SdB
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.LocVol NumberField IsDedekindDomain PI.OmLocU
namespace PI.OmLocU.SdB
theorem _root_.solution : CondAllF := Formalism.L2.SG.Pf.conductor_inverse_different
end PI.OmLocU.SdB
