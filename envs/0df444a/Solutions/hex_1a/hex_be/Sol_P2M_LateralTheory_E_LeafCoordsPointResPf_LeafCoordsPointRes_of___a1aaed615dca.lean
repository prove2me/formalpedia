-- Prove2me | solution 1 for P2M_LateralTheory_E_LeafCoordsPointResPf_LeafCoordsPointRes_of___a1aaed615dca
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:14:12.881259+00:00
-- url     : https://prove2.me/submissions/19af65be-f548-461c-bc56-ff3bdb7c0247

import Definitions.hex_d0.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPf
import Definitions.hex_f6.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPfDelta
import Theorems.hex_61.hex_c5.Thm_LateralTheory_E_LeafCoordsPointResPf_LeafResDimI_of
import Theorems.hex_81.hex_cb.Thm_P2M_LateralTheory_E_LeafCoordsPointResPf_LeafCoordsPointRes_of__4ebc9b6d0c16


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
theorem _root_.solution (hS : LeafResSpanD) (hY : LeafResY) : LeafCoordsPointRes :=
  LeafCoordsPointRes_of' (LeafResDimI_of hS) hY
end LateralTheory.E.LeafCoordsPointResPf
