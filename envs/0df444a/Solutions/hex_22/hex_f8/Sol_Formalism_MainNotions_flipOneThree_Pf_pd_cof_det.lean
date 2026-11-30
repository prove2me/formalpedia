-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.pd_cof_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:45:08.902354+00:00
-- url     : https://prove2.me/submissions/17f62228-b67b-4a0f-85f4-6a1d718e33b5

import Definitions.hex_c4.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_DetFactsPAlt
import Definitions.hex_4f.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_PdAevalScale
import Theorems.hex_5c.hex_1a.Thm_Formalism_MainNotions_flipOneThree_Pf_pdZ_eq
import Theorems.hex_e1.hex_74.Thm_Formalism_MainNotions_flipOneThree_Pf_cofY_mapMatrix
import Theorems.hex_d5.hex_80.Thm_Formalism_MainNotions_flipOneThree_Pf_detY_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial
variable (A : Type) [CommRing A] (r : ℕ)
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution : cofY A r (detY A r) = (pdW A r).det * detY A r ^ (r - 1) := by
  rw [detY_eq]
  have h1 : cofY A r (genY A r).det = ((cofY A r).mapMatrix (genY A r)).det :=
    RingHom.map_det (cofY A r).toRingHom (genY A r)
  rw [h1, cofY_mapMatrix, pdZ_eq, Matrix.det_mul, Matrix.det_transpose, Matrix.det_adjugate,
    Fintype.card_fin]
  ring
end Formalism.MainNotions.flipOneThree.Pf
