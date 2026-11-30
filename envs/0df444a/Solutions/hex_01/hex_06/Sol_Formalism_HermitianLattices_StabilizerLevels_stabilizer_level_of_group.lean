-- Prove2me | solution 1 for Formalism.HermitianLattices.StabilizerLevels.stabilizer_level_of_group
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:48:35.063053+00:00
-- url     : https://prove2.me/submissions/050ca1a0-e6b7-4a55-a341-7cb519c55c7e

import Mathlib
import Definitions.hex_99.hex_3a.Def_Formalism_GL3MeanSquares_CongruenceTorsion
import Definitions.hex_9a.hex_ee.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DifferenceStableUnderAction
import Definitions.hex_d3.hex_61.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DifferentIdealConditions
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_93.hex_66.Def_Formalism_TameInertiaTowers_TowerFieldFoundations
import Definitions.hex_b1.hex_4f.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_CongruenceSubgroupTorsionFree
import Theorems.hex_a4.hex_bc.Thm_Formalism_HermitianLattices_StabilizerLevels_PfB_stabG_of_proG
import Theorems.hex_ca.hex_dc.Thm_Formalism_HermitianLattices_StabilizerLevels_PfB_stabLevelProG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.StabilizerLevels
namespace Formalism.HermitianLattices.StabilizerLevels
theorem _root_.solution : StabLevelG := PfB.stabG_of_proG PfB.stabLevelProG
end Formalism.HermitianLattices.StabilizerLevels
