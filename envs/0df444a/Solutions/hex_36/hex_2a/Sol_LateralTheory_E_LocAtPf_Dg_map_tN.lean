-- Prove2me | solution 1 for LateralTheory.E.LocAtPf.Dg_map_tN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T15:40:20.50486+00:00
-- url     : https://prove2.me/submissions/0f9d0263-5596-41c2-9b26-04c9d21d0c55

import Definitions.hex_24.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_SHExistsPf
import Definitions.hex_1f.hex_c6.Def_Development_EtaleCohomology_EtaleSheaves_LocAtPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.E LateralTheory.E.LocAtPf
variable {A : Type} [CommRing A] (S : Submonoid A)
namespace LateralTheory.E.LocAtPf
theorem _root_.solution {a b : DivIdx S} (f : a ⟶ b) (x : A) :
    (Dg S).map f ((tN S).app a x) = (tN S).app b x := tr_alg S f.le x
end LateralTheory.E.LocAtPf
