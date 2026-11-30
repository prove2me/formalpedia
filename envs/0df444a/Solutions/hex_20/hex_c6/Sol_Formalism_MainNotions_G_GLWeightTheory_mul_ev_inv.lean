-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.mul_ev_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:16:22.4776+00:00
-- url     : https://prove2.me/submissions/31c09aa9-0fdd-48b2-ad9c-22ef878f5f05

import Definitions.hex_82.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MulLaurentSup
import Definitions.hex_81.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IdentityEvaluationGenericMatrix
import Theorems.hex_85.hex_7a.Thm_Formalism_MainNotions_G_GLWeightTheory_mul_ev_alg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (R : Type*) [CommRing R] (n : ℕ) :
    mul_ev R n (IsLocalization.Away.invSelf (S := GLCoord R n) (genMat R n).det) = 1 := by
  have h := congrArg (mul_ev R n)
    (IsLocalization.Away.mul_invSelf (S := GLCoord R n) (genMat R n).det)
  rw [map_mul, map_one, mul_ev_alg, identity_evaluation_generic_det, one_mul] at h
  exact h
end Formalism.MainNotions.G.GLWeightTheory
