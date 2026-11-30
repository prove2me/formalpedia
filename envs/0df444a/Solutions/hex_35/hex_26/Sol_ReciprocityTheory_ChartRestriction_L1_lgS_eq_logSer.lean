-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.lgS_eq_logSer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:32:17.374588+00:00
-- url     : https://prove2.me/submissions/83d1864d-beb4-498b-a9d1-5e394a2f5a00

import Mathlib
import Definitions.hex_83.hex_08.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_CoeffOneSubstOfConstantCoeffEqZero
import Definitions.hex_13.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_BridgeTwoMore
import Definitions.hex_0b.hex_a8.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_AdditionAdditionRing
import Definitions.hex_26.hex_c8.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ShortWIntModel
import Theorems.hex_16.hex_0b.Thm_Formalism_L2_Th1_A_expSpec
import Theorems.hex_c4.hex_02.Thm_Formalism_L2_Th1_A_logSpec
import Theorems.hex_ab.hex_0b.Thm_Formalism_L2_Th1_A_uSerEq
import Theorems.hex_13.hex_d9.Thm_ReciprocityTheory_ChartRestriction_L1_lgS_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open PowerSeries Formalism.G Formalism.LT Formalism.L2.Th1.CM
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution {K : Type} [Field K] [CharZero K] (g2 g3 : K) :
    lgS g2 g3 = Formalism.L2.Th1.A.logSer (Formalism.L2.Th1.A.shortW g2 g3) := by
  obtain ⟨h0, -, -, -⟩ := Formalism.L2.Th1.A.logSpec K (Formalism.L2.Th1.A.shortW g2 g3)
  obtain ⟨-, -, -, h4, -⟩ := Formalism.L2.Th1.A.expSpec K (Formalism.L2.Th1.A.shortW g2 g3)
  refine (lgS_unique g2 g3 _ h0 ?_).symm
  rw [Formalism.L2.Th1.A.uSerEq K g2 g3]
  exact h4
end ReciprocityTheory.ChartRestriction.L1
