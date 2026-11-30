-- Prove2me | solution 1 for GlobalTheory.FlagMod.Frames.isLB_detOm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:02:19.332933+00:00
-- url     : https://prove2.me/submissions/5951a797-cc1d-4f2b-b584-c79673b7db40

import Mathlib
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsChartOfIsLocalRing
import Definitions.hex_8c.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueSubMemInitSpan
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_58.hex_7b.Thm_GlobalTheory_FlagMod_ev_detChg_mul
import Theorems.hex_cf.hex_63.Thm_GlobalTheory_FlagMod_isLB_of_ev
import Theorems.hex_44.hex_29.Thm_GlobalTheory_FlagMod_le_preimage_inf
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagMod
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
open GlobalTheory.FlagMod.Frames
variable {Z : Scheme.{0}} {π : Z ⟶ Y.X} (F : Frames Y π) {S S' : Type} [CommRing S] [CommRing S']
namespace GlobalTheory.FlagMod.Frames
theorem _root_.solution : F.detOm.IsLB :=
  GlobalTheory.CechPic.isLB_dual (A := ⟨F.J, F.U, fun k k' => Units.map
    (π.appLE ((F.M k).U ⊓ (F.M k').U) (F.U k ⊓ F.U k') (inf_le_inf (F.le k) (F.le k'))).hom.toMonoidHom
      (detChg (F.M k).toMChart (F.M k').toMChart)⟩)
    (isLB_of_ev _ F.cover fun k k' k'' _ _ z h₁ h₂ h₃ => by
      have a := F.inM (le_preimage_mono inf_le_left h₁) rfl
      have b := F.inM (le_preimage_mono inf_le_right h₁) rfl
      have d := F.inM (le_preimage_mono inf_le_right h₂) rfl
      exact (congrArg₂ (· * ·) (ev_appLE z π _ h₁ (le_preimage_inf a b) _)
        (ev_appLE z π _ h₂ (le_preimage_inf b d) _)).trans
        ((ev_detChg_mul _ _ _ _ _ _ (le_preimage_inf a d)).trans (ev_appLE z π _ h₃ _ _).symm))
end GlobalTheory.FlagMod.Frames
