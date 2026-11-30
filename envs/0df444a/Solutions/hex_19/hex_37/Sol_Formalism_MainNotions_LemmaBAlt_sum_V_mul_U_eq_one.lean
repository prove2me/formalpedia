-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.sum_V_mul_U_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:00:15.889987+00:00
-- url     : https://prove2.me/submissions/972b7618-2de7-49f4-b7d7-239a06ce58d2

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
import Theorems.hex_e0.hex_9d.Thm_Formalism_MainNotions_LemmaBAlt_sum_U_mul_V_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
open Formalism.MainNotions.G.GLWeightTheory
variable {N n : ℕ} (LL : Letters (Fin N)) (S : Set (Fin N)) (jj : Fin n)
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution : ∑ m, twistRowVector N jj m * twistColumnVector N jj m = 1 := by
  rw [← sum_U_mul_V_eq_one (N := N) jj]; exact Finset.sum_congr rfl fun m _ => mul_comm _ _
end Formalism.MainNotions.LemmaBAlt
