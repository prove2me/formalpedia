-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.family_first_bound_of_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T12:10:54.607255+00:00
-- url     : https://prove2.me/submissions/7bcdcfa4-e740-4f27-8c6f-5bdf9de3203d

import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
import Definitions.hex_f2.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoord
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Theorems.hex_d9.hex_81.Thm_Formalism_MainNotions_flipTwoThree_family_mass_count_bound
import Theorems.hex_2a.hex_66.Thm_Formalism_MainNotions_flipTwoThree_familyOpNorm_of_theta_mass


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (a2 : admF2 Fm) : ConclusionF2 Fm :=
  familyOpNorm_of_theta_mass Fm a2 (family_mass_count_bound Fm)
end Formalism.MainNotions.flipTwoThree
