-- Prove2me | solution 1 for Formalism.L2.G.mRatSpan_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:01:09.300407+00:00
-- url     : https://prove2.me/submissions/4e1106c8-794b-4830-a8bd-13f2377fae6d

import Definitions.hex_b7.hex_74.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CmpCMemMIff
import Definitions.hex_3b.hex_65.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ExistsPrimeToLe
import Definitions.hex_46.hex_3c.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfRatInv
import Definitions.hex_82.hex_73.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfWeak
import Definitions.hex_43.hex_99.Def_Formalism_LocalToGlobal_GroupLattices_StdSubAtOfRing
import Definitions.hex_f9.hex_07.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IsUnitDetBlockPreimage
import Definitions.hex_53.hex_10.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtRec
import Definitions.hex_00.hex_37.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieLat
import Theorems.hex_16.hex_51.Thm_Formalism_L2_G_posCompat_rec
import Theorems.hex_82.hex_0b.Thm_Formalism_L2_G_actE_rec
import Theorems.hex_2d.hex_69.Thm_Formalism_L2_G_chiRat_rec
import Theorems.hex_cb.hex_62.Thm_Formalism_BasicNotions_D7_val_nonneg_iff
import Theorems.hex_1b.hex_33.Thm_Formalism_L2_G_Cmp_mRatSpan_of_rat_inv
import Theorems.hex_7f.hex_b1.Thm_Formalism_L2_G_Cmp_ratBasis_of
import Theorems.hex_b8.hex_e3.Thm_Formalism_L2_G_Cmp_ratLev_of
import Theorems.hex_06.hex_3a.Thm_Formalism_L2_G_Cmp_ratTup_of_weak
import Theorems.hex_68.hex_fc.Thm_Formalism_L2_G_val_nonneg_iff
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
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
    (hfrac : IsFractionRing (D.gat u w hg).O (D.gat u w hg).Kf) (hfin : (D.gat u w hg).FinClasses)
    (hw : WeakApprox (D.gat u w hg) (locAt X u w hg I.B).iw) :
    MRatSpan (D.gat u w hg).P (D.gat u w hg).comp (I.embW u w hg) (D.gat u w hg).M :=
  mRatSpan_of_rat_inv (D.gat u w hg) (I.embW u w hg) (D.plEq w)
    (fun x => (val_nonneg_iff D w x).symm.trans (I.embW_int u w hg x)) hfin
    (ratLev_of (D.gat u w hg) (I.embW u w hg) (locAt X u w hg I.B).iw _ (posCompat_rec H u w hg) (actE_rec I u w hg)
      (chiRat_rec H u w hg))
    (ratBasis_of (D.gat u w hg) (I.embW u w hg) (locAt X u w hg I.B).iw _ (posCompat_rec H u w hg)
      (ratTup_of_weak (D.gat u w hg) (locAt X u w hg I.B).iw hw))
end Formalism.L2.G
