-- Prove2me | solution 1 for PI.VolStabSW.exOmT_of_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:27:46.041863+00:00
-- url     : https://prove2.me/submissions/9c112f5c-9560-47ba-b92b-6388537e0edb

import Mathlib
import Definitions.hex_af.hex_db.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_FibDis
import Definitions.hex_48.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_ExOmTOfSteps
import Definitions.hex_d5.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TensTop
import Definitions.hex_17.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DensFibV
import Definitions.hex_fa.hex_08.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_FibTop
import Theorems.hex_03.hex_6e.Thm_PI_VolStabSW_fibInfEx_of_core
import Theorems.hex_40.hex_bd.Thm_PI_VolStabSW_fibVEx_of_core
import Theorems.hex_c1.hex_04.Thm_PI_VolStabSW_exOmT_of_open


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
theorem _root_.solution (h1 : FreeOpen) (h2 : DensInf) (h3 : DensV) (h4 : SdUniq) (h5 : RestrProd) :
    ExOmT := exOmT_of_open (fibInfEx_of_core h1 h2) (fibVEx_of_core h1 h3) h4 h5
end PI.VolStabSW
