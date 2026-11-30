-- Prove2me | solution 1 for LateralTheory.E.LeafCoordsPointResPf.nu_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:07:53.058942+00:00
-- url     : https://prove2.me/submissions/436f88de-a8e2-40af-8f56-05d17b436f6e

import Definitions.hex_f6.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPfDelta
import Definitions.hex_35.hex_d9.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPfNu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoordsPointResPf
open LateralTheory.E.LeafCoordsPf LateralTheory.E.LeafCoordsPointPf
open scoped TensorProduct
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (I : Ideal B) (P : Ideal B) [P.IsPrime]
namespace LateralTheory.E.LeafCoordsPointResPf
theorem _root_.solution : Function.Surjective (nu (A := A) I P) := by
  apply LinearMap.lTensor_surjective
  exact KaehlerDifferential.map_surjective_of_surjective A A B (B ⧸ I) Ideal.Quotient.mk_surjective
end LateralTheory.E.LeafCoordsPointResPf
