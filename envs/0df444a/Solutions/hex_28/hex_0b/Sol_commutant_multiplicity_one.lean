-- Prove2me | solution 1 for commutant_multiplicity_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T16:03:55.469305+00:00
-- url     : https://prove2.me/submissions/ad968f27-f9da-4b11-bdd7-77a8f72fa856

import Mathlib
import Definitions.hex_73.hex_96.Def_Formalism_PeriodIntegrals_UMultOne
import Definitions.hex_66.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CommutingMultiplicity_CommMultOf
import Definitions.hex_4b.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CommutingMultiplicity_SchurStepAlt
import Definitions.hex_c4.hex_d4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CommutingMultiplicity_InjStep
import Definitions.hex_65.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CommutingMultiplicity_IntegrableEntry
import Definitions.hex_7b.hex_65.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CommMult
import Theorems.hex_4c.hex_85.Thm_PI_UnitaryGroupMassFormula_CommMult_avStep
import Theorems.hex_1b.hex_15.Thm_PI_UnitaryGroupMassFormula_CommMult_commMult_of
import Theorems.hex_ad.hex_a7.Thm_PI_UnitaryGroupMassFormula_CommMult_injStep
import Theorems.hex_a1.hex_f7.Thm_PI_UnitaryGroupMassFormula_CommMult_schurStep
import Theorems.hex_61.hex_f0.Thm_UpperTheory_Reformulated_B_SchurIrreducible_schurStep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.UMultOne.CommutantMult :=
  PI.UnitaryGroupMassFormula.CommMult.commMult_of PI.UnitaryGroupMassFormula.CommMult.schurStep PI.UnitaryGroupMassFormula.CommMult.injStep PI.UnitaryGroupMassFormula.CommMult.avStep
