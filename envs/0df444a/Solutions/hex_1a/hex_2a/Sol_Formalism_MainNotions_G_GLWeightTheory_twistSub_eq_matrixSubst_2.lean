-- Prove2me | solution 2 for Formalism.MainNotions.G.GLWeightTheory.twistSub_eq_matrixSubst
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:48:17.228774+00:00
-- url     : https://prove2.me/submissions/f0d448c0-1424-4744-b57a-1b5a94d71582

import Definitions.hex_ca.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_ObjPol
import Definitions.hex_68.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_TwistSubEqMatrixSubst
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
open Formalism.MainNotions.G
variable {R B B' : Type*} [CommRing R] [CommRing B] [CommRing B'] {ι : Type*} {n : ℕ} (LL : Letters ι) (S : Set ι)
theorem solution (j : Fin n) :
    twistSub (R := R) LL S j = matrixSubst LL S (coefL R n) (twistMat R n j 1) (twistMat R n j (-1)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
