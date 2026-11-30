-- Prove2me | solution 1 for local_cartan_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T16:07:46.05874+00:00
-- url     : https://prove2.me/submissions/71d655db-3c51-48c2-8bf7-fec9d58d4166

import Mathlib
import Definitions.hex_22.hex_76.Def_Formalism_PeriodIntegrals_SqPair
import Definitions.hex_48.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalCartanPairs_FiniteAdeleIdempotentOfFMulSelf
import Definitions.hex_02.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalCartanPairs_HyperbolicPlane
import Definitions.hex_b9.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalCartanPairs_PairDichotomy
import Definitions.hex_12.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalCartanPairs_PairSelection
import Definitions.hex_60.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalCartanPairs_CmpSplit
import Definitions.hex_68.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalCartanPairs_StepGlue
import Definitions.hex_65.hex_58.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocCartanPair
import Theorems.hex_e2.hex_88.Thm_P2M_PI_SqPair_LCP_pair_split__894e7521d033
import Theorems.hex_e7.hex_1e.Thm_PI_SqPair_LCP_base_lagrangian
import Theorems.hex_16.hex_1d.Thm_PI_SqPair_LCP_hyperbolic_plane
import Theorems.hex_16.hex_79.Thm_PI_SqPair_LCP_locCartanPair_of
import Theorems.hex_80.hex_2b.Thm_PI_SqPair_LCP_pair_dichotomy
import Theorems.hex_aa.hex_a1.Thm_PI_SqPair_LCP_pair_selection
import Theorems.hex_bd.hex_a9.Thm_PI_SqPair_LCP_step_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.SqPair.LocCartanPair :=
  PI.SqPair.LCP.locCartanPair_of PI.SqPair.LCP.pair_dichotomy PI.SqPair.LCP.base_lagrangian
    (PI.SqPair.LCP.step_of PI.SqPair.LCP.pair_selection PI.SqPair.LCP.hyperbolic_plane
      PI.SqPair.LCP.pair_split')
