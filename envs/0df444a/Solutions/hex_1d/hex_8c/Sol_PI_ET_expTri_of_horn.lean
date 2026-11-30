-- Prove2me | solution 1 for PI.ET.expTri_of_horn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T09:49:17.191975+00:00
-- url     : https://prove2.me/submissions/26caa1d7-87d0-443e-a974-99f9de80a453

import Mathlib
import Definitions.hex_0b.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExponentialTriangular_ExpTriOf
import Definitions.hex_ad.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExponentialTriangular_SpecExists
import Definitions.hex_5c.hex_87.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExponentialTriangular_PsumEqRange
import Definitions.hex_47.hex_87.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExponentialTriangular_ExpTriOfHorn
import Theorems.hex_9f.hex_f9.Thm_PI_ET_abelSq
import Theorems.hex_1c.hex_e3.Thm_PI_ET_euclTri
import Theorems.hex_e2.hex_97.Thm_PI_ET_expTri_of
import Theorems.hex_61.hex_8d.Thm_PI_ET_hsEq
import Theorems.hex_c8.hex_39.Thm_PI_ET_specExists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.ET
namespace PI.ET
theorem _root_.solution (hH : Horn) : PI.ExpTri :=
  expTri_of specExists hsEq hH abelSq euclTri
end PI.ET
