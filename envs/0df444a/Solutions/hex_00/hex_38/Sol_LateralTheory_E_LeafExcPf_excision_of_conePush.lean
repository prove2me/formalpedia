-- Prove2me | solution 1 for LateralTheory.E.LeafExcPf.excision_of_conePush
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:48:26.445139+00:00
-- url     : https://prove2.me/submissions/33c822b9-5082-4d27-a8f2-a7f52747497e

import Definitions.hex_0a.hex_a6.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision
import Definitions.hex_ee.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision_ExcisionOfConePush
import Theorems.hex_fe.hex_2d.Thm_LateralTheory_E_LeafExcPf_LeafMono_pf
import Theorems.hex_0f.hex_63.Thm_LateralTheory_E_LeafExcPf_LeafExc_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafExcPf
variable (R : Type) [CommRing R]
namespace LateralTheory.E.LeafExcPf
theorem _root_.solution (hRel : LateralTheory.E.t_E6Cut.LeafRel) (hSq : LeafSq) (hCone : LeafConePush) :
    LateralTheory.E.t_E6Cut.LeafExc :=
  LeafExc_of hRel LeafMono_pf hSq hCone
end LateralTheory.E.LeafExcPf
