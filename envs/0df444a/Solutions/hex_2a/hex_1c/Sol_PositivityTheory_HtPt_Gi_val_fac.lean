-- Prove2me | solution 1 for PositivityTheory.HtPt.Gi.val_fac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:03:50.040836+00:00
-- url     : https://prove2.me/submissions/ebabc059-a68d-4461-b997-1063d83f3f66

import Definitions.hex_41.hex_aa.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfMain
import Definitions.hex_96.hex_ac.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GiResGeo
import Theorems.hex_67.hex_7a.Thm_PositivityTheory_HtPt_Gi_val_comp
import Theorems.hex_fc.hex_08.Thm_PositivityTheory_HtPt_Gi_comp_mem
import Theorems.hex_54.hex_39.Thm_CoverDenseAlt_val_comp
import Theorems.hex_c5.hex_77.Thm_GlobalTheory_ZH_RatModel_IsHom_val_comp
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_8d.hex_ba.Thm_ReciprocityTheory_AnForm_R_val_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar.BT
  GlobalTheory.CompanionTheory.Ar.BT.SubOrder PositivityTheory.HtPt.Twhopf
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gi
variable {Z : Scheme.{0}} {W : Over Z} {U : W.left.Opens} (hU : IsAffineOpen U)
namespace PositivityTheory.HtPt.Gi
theorem _root_.solution {W' : Over Z} {U' : W'.left.Opens} (hU' : IsAffineOpen U') (k : affOver hU ⟶ W')
    (hk : ⊤ ≤ k.left ⁻¹ᵁ U') {B : Type} [CommRing B] {f : Spec (CommRingCat.of B) ⟶ Z} (z : Over.mk f ⟶ W)
    (h : ⊤ ≤ z.left ⁻¹ᵁ U) (b : Over.mk f ⟶ W') (hb : b = fac hU z h ≫ k) :
    ∃ h', ∀ s, valHom (B := B) b.left U' h' s =
      valHom (B := B) z.left U h (valHom (B := Γ(W.left, U)) k.left U' hk s) :=
  ⟨comp_mem _ k hk b hb, fun s => val_comp (B := Γ(W.left, U)) hU' (fac hU z h) _ rfl k hk b hb _ s⟩
end PositivityTheory.HtPt.Gi
