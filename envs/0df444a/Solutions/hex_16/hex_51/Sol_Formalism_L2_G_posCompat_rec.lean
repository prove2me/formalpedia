-- Prove2me | solution 1 for Formalism.L2.G.posCompat_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:09:10.487336+00:00
-- url     : https://prove2.me/submissions/92f726e2-3ca7-4112-95e0-b4b39deb0e29

import Definitions.hex_b7.hex_74.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CmpCMemMIff
import Definitions.hex_3b.hex_65.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ExistsPrimeToLe
import Definitions.hex_46.hex_3c.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfRatInv
import Definitions.hex_82.hex_73.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfWeak
import Definitions.hex_43.hex_99.Def_Formalism_LocalToGlobal_GroupLattices_StdSubAtOfRing
import Definitions.hex_f9.hex_07.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IsUnitDetBlockPreimage
import Definitions.hex_53.hex_10.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtRec
import Definitions.hex_00.hex_37.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieLat
import Theorems.hex_2f.hex_22.Thm_Formalism_L2_G_Cmp_tPos_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.L2.G.Cmp Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.Herm.Herm0 D}
variable {T : ∀ u : D.what₂.Word, Forms0 D u} {Gt : GatTies D} {I : CmpIn D X}
namespace Formalism.L2.G
theorem _root_.solution (H : CmpCore T Gt I) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) :
    PosCompat (D.gat u w hg) (I.embW u w hg) (locAt X u w hg I.B).iw
      (fun v s => tPos (sigD D) (tEL D) (Gt.gat_pos u w hg) v s) := by
  intro v s x
  rw [tPos_apply]
  exact H.pos u w hg v s x
end Formalism.L2.G
