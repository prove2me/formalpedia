-- Prove2me | solution 1 for PI.Final.FglPhSplit.norm_units_of_calculation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:59:22.167124+00:00
-- url     : https://prove2.me/submissions/83abb8a5-5a74-4fa5-af28-232885f18e37

import Mathlib
import Definitions.hex_5d.hex_6b.Def_Formalism_PeriodIntegrals_FglPhSplit
import Definitions.hex_47.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupSplitting_Development
import Definitions.hex_48.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupSplitting_AddPreservesExpCongruence
import Definitions.hex_7e.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupSplitting_OrthogonalSplitPolarizationVanishes
import Definitions.hex_d3.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupSplitting_ExpCongruenceExtendsToSum
import Definitions.hex_1b.hex_4e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FglPhSplit
import Theorems.hex_73.hex_1e.Thm_PI_FglPhSplit_Wk_addPreservesExpCongruence
import Theorems.hex_8e.hex_71.Thm_PI_FglPhSplit_Wk_expCongruenceExtendsToSum
import Theorems.hex_06.hex_0d.Thm_PI_FglPhSplit_Wk_orthogonalSplitPolarizationVanishes
import Theorems.hex_00.hex_77.Thm_PI_FglPhSplit_Wk_target_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.Final PI.Final.FglPhSplit
namespace PI.Final.FglPhSplit
theorem _root_.solution : PI.FglPhSplit.Target :=
  PI.FglPhSplit.Wk.target_of PI.FglPhSplit.Wk.orthogonalSplitPolarizationVanishes PI.FglPhSplit.Wk.addPreservesExpCongruence
    PI.FglPhSplit.Wk.expCongruenceExtendsToSum
end PI.Final.FglPhSplit
