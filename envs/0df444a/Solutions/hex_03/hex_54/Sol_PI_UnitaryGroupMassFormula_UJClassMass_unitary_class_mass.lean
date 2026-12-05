-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.UJClassMass.unitary_class_mass
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:41:13.372661+00:00
-- url     : https://prove2.me/submissions/1525c58a-eccf-45cd-8609-5ef0acde9881

import Definitions.hex_03.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_UJClassMassOfHerm
import Definitions.hex_b3.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_PHermCL
import Definitions.hex_2a.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_PHermXB
import Definitions.hex_7c.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_LocalIntegralOfSubstitution
import Definitions.hex_08.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_TcoordBound
import Definitions.hex_d7.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_PHermC
import Definitions.hex_0d.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_LatticesCloseLocally
import Definitions.hex_18.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_UnitaryClassMass
import Theorems.hex_c1.hex_f6.Thm_unitary_class_mass_hermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.UJClassMass
theorem solution : PI.UJClassMass2.UJClassMass := by
  exact @unitary_class_mass_hermitian
