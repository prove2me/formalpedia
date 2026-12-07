-- Prove2me | solution 2 for Formalism.MainNotions.PlaneGram.TwistData.liftE_mw
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:52:11.167486+00:00
-- url     : https://prove2.me/submissions/122ad81f-6ef3-4d4f-ad6b-bd01bb797f79

import Definitions.hex_5f.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_DigitPartMonomial
import Definitions.hex_8d.hex_2e.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_CgeZeroIffIntegral
import Definitions.hex_43.hex_e5.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_DdivOnLetterMonomial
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
variable {K : Type} [Field K]
open Formalism.MainNotions.PlaneGram.TwistData
variable (D : TwistData K) (p : ℕ)
theorem solution (α : D.EA) (t : D.Tau) (a : Fin D.r) :
    D.liftE p α (D.mw t, a) = α (Sum.inr t, a) / D.P p t := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
