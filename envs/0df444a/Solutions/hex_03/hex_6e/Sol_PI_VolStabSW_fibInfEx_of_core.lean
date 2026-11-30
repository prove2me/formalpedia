-- Prove2me | solution 1 for PI.VolStabSW.fibInfEx_of_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T12:01:40.619474+00:00
-- url     : https://prove2.me/submissions/6e3dcd70-9c80-4814-8dbf-3731a4586ca8

import Mathlib
import Definitions.hex_af.hex_db.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_FibDis
import Definitions.hex_48.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_ExOmTOfSteps
import Definitions.hex_d5.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TensTop
import Definitions.hex_17.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DensFibV
import Definitions.hex_fa.hex_08.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_FibTop
import Theorems.hex_4f.hex_b6.Thm_PI_VolStabSW_tensAll_of
import Theorems.hex_95.hex_33.Thm_PI_VolStabSW_DiscreteGroups_fibOfDens_holds
import Theorems.hex_17.hex_87.Thm_PI_VolStabSW_fibInfEx_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain MeasureTheory PI.VolFromSW Topology
open scoped TensorProduct
namespace PI.VolStabSW
theorem _root_.solution (h1 : FreeOpen) (h2 : DensInf) : FibInfEx := fibInfEx_of DiscreteGroups.fibOfDens_holds (tensAll_of h1) h2
end PI.VolStabSW
