-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.q_hs_add_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:15:10.700963+00:00
-- url     : https://prove2.me/submissions/4a286f09-aff9-4e62-95d0-32008424f70b

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_7d.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PairTermsOfFlagRigidity
import Theorems.hex_1d.hex_ed.Thm_Formalism_MainNotions_FrobeniusProjectedBounds_hsNormSq_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (A B : H →L[ℂ] G) : hsNormSq (A + B) ≤ 2 * hsNormSq A + 2 * hsNormSq B := by
  rw [FrobeniusProjectedBounds.hsNormSq_eq, FrobeniusProjectedBounds.hsNormSq_eq, FrobeniusProjectedBounds.hsNormSq_eq, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [ContinuousLinearMap.add_apply]
  have h := norm_add_le (A (stdOrthonormalBasis ℂ H i)) (B (stdOrthonormalBasis ℂ H i))
  nlinarith [norm_nonneg (A (stdOrthonormalBasis ℂ H i) + B (stdOrthonormalBasis ℂ H i)),
    norm_nonneg (A (stdOrthonormalBasis ℂ H i)), norm_nonneg (B (stdOrthonormalBasis ℂ H i)),
    sq_nonneg (‖A (stdOrthonormalBasis ℂ H i)‖ - ‖B (stdOrthonormalBasis ℂ H i)‖)]
end Formalism.MainNotions.BridgeLemma
