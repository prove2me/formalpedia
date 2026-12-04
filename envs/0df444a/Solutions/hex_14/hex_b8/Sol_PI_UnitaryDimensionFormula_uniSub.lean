-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.uniSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:07:37.843329+00:00
-- url     : https://prove2.me/submissions/8583ec17-676d-495c-a7b3-7f626c5efd0c

import Mathlib
import Definitions.hex_b2.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GGMirabolicBase
import Definitions.hex_04.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IndexGe
import Definitions.hex_80.hex_ec.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UniAMulDiag
import Definitions.hex_59.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxAUni
import Theorems.hex_3c.hex_28.Thm_PI_UnitaryDimensionFormula_uniA_mul
import Theorems.hex_7b.hex_01.Thm_PI_UnitaryDimensionFormula_uniA_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.UnitaryDimensionFormula
open Matrix
namespace PI.UnitaryDimensionFormula
theorem _root_.solution : UniSub := by
  intro F _ k x y hx hy
  exact ⟨uniA_mul x y hx hy, uniA_inv x hx⟩
end PI.UnitaryDimensionFormula
