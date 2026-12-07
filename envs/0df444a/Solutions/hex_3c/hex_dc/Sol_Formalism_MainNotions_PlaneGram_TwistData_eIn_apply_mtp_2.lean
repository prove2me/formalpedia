-- Prove2me | solution 2 for Formalism.MainNotions.PlaneGram.TwistData.eIn_apply_mtp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:59:14.181894+00:00
-- url     : https://prove2.me/submissions/7ffc7294-1c17-409a-9721-effc407d2431

import Definitions.hex_1a.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_GlobalTheory
import Definitions.hex_ed.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_SubstitutedExponentApplyLabel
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
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.PlaneGram.TwistData
variable {K : Type} [Field K] (D : TwistData K)
theorem solution (ζ : D.EM) (t : D.Tau) (a : Fin D.r) : eIn D.outP ζ (D.mtp t, a) = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
