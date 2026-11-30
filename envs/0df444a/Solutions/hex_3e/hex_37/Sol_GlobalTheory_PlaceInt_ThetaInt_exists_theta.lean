-- Prove2me | solution 1 for GlobalTheory.PlaceInt.ThetaInt.exists_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:52:51.605971+00:00
-- url     : https://prove2.me/submissions/2425ba6c-64ae-4148-8fb5-eda62156bfac

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_28.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GaugeThirdDifferenceSymmetryIntegralExponentials
import Theorems.hex_54.hex_94.Thm_GlobalTheory_PlaceInt_ThetaInt_mp_pt
import Theorems.hex_46.hex_83.Thm_GlobalTheory_PlaceInt_ThetaInt_mp_addOf
import Theorems.hex_9e.hex_a1.Thm_GlobalTheory_PlaceInt_ThetaInt_cls_add_left
import Theorems.hex_e4.hex_42.Thm_GlobalTheory_PlaceInt_ThetaInt_cls_add_right
import Theorems.hex_8a.hex_8c.Thm_GlobalTheory_PlaceInt_ThetaInt_act_addOf
import Theorems.hex_6d.hex_18.Thm_GlobalTheory_PlaceInt_ThetaInt_ev_hL
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_01.Thm_Formalism_MainNotions_LocalQuadraticParts_ClosedAbsoluteShare_const
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_68.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_addOf
import Theorems.hex_ff.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_comp1
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_pt
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.ThetaInt
variable {V : Type} [CommRing V] {d : ℕ} (K : Type) [CommRing K] [Algebra ℚ K] [Algebra V K]
variable {O : Type} [CommRing O] [StarRing O] (B : FB V d O) {h : PS K 2 d}
namespace GlobalTheory.PlaceInt.ThetaInt
theorem _root_.solution (hi : Function.Injective (algebraMap V K)) (hh : B.IsCanonGauge K h) (w : O) :
    ∃ Θ : PS V 3 d, IsTheta B K h w Θ := by
  have gpA : ∀ a : Pt V 3 d, GP a → GP (comp1 (B.A.act w) a) := fun a ha => gp_comp1 _ a (B.A.const w) ha
  have gpS : ∀ a b : Pt V 3 d, GP a → GP b → GP (addOf B.G.F a b) :=
    fun a b ha hb => gp_addOf _ B.G.const a b ha hb
  have hLc : ∀ a : Pt V 3 d, GP a → QuotientAddGroup.mk' (intExp V d K hi 3) (ev ![mp K a] (B.hL K h w)) =
      cls K hi h a (comp1 (B.A.act w) a) := by
    intro a ha
    rw [ev_hL K B h w a ha]
    rfl
  have PL : ∀ a b c : Pt V 3 d, GP a → GP b → GP c →
      cls K hi h (addOf B.G.F a b) (comp1 (B.A.act w) c) =
        cls K hi h a (comp1 (B.A.act w) c) + cls K hi h b (comp1 (B.A.act w) c) :=
    fun a b c ha hb hc => cls_add_left K B hi hh a b _ ha hb (gpA c hc)
  have PR : ∀ a b c : Pt V 3 d, GP a → GP b → GP c →
      cls K hi h a (comp1 (B.A.act w) (addOf B.G.F b c)) =
        cls K hi h a (comp1 (B.A.act w) b) + cls K hi h a (comp1 (B.A.act w) c) := by
    intro a b c ha hb hc
    rw [act_addOf B w b c hb hc]
    exact cls_add_right K B hi hh a _ _ ha (gpA b hb) (gpA c hc)
  have es : ∀ a b : Pt V 3 d, GP a → GP b → addOf (B.FK K) (mp K a) (mp K b) = mp K (addOf B.G.F a b) :=
    fun a b ha hb => (mp_addOf K B.G a b ha hb).symm
  have hx : GP (pt V (n := 3) d 0) := gp_pt 0
  have hy : GP (pt V (n := 3) d 1) := gp_pt 1
  have hz : GP (pt V (n := 3) d 2) := gp_pt 2
  have hxy := gpS _ _ hx hy
  have hxz := gpS _ _ hx hz
  have hyz := gpS _ _ hy hz
  have hxyz := gpS _ _ hxy hz
  have hmem : ev ![mp K (addOf B.G.F (addOf B.G.F (pt V d 0) (pt V d 1)) (pt V d 2))] (B.hL K h w)
      - ev ![mp K (addOf B.G.F (pt V d 0) (pt V d 1))] (B.hL K h w)
      - ev ![mp K (addOf B.G.F (pt V d 0) (pt V d 2))] (B.hL K h w)
      - ev ![mp K (addOf B.G.F (pt V d 1) (pt V d 2))] (B.hL K h w)
      + ev ![mp K (pt V d 0)] (B.hL K h w) + ev ![mp K (pt V d 1)] (B.hL K h w)
      + ev ![mp K (pt V (n := 3) d 2)] (B.hL K h w) ∈ intExp V d K hi 3 := by
    rw [← QuotientAddGroup.eq_zero_iff, ← QuotientAddGroup.mk'_apply]
    simp only [map_add, map_sub]
    rw [hLc _ hxyz, hLc _ hxy, hLc _ hxz, hLc _ hyz, hLc _ hx, hLc _ hy, hLc _ hz,
      PL _ _ _ hxy hz hxyz, PL _ _ _ hx hy hxyz, PR _ _ _ hx hxy hz, PR _ _ _ hy hxy hz, PR _ _ _ hz hxy hz,
      PR _ _ _ hx hx hy, PR _ _ _ hy hx hy, PR _ _ _ hz hx hy,
      PL _ _ _ hx hy hxy, PR _ _ _ hx hx hy, PR _ _ _ hy hx hy,
      PL _ _ _ hx hz hxz, PR _ _ _ hx hx hz, PR _ _ _ hz hx hz,
      PL _ _ _ hy hz hyz, PR _ _ _ hy hy hz, PR _ _ _ hz hy hz]
    abel
  obtain ⟨-, u, hu⟩ := hmem
  refine ⟨u, ?_⟩
  unfold IsTheta
  dsimp only
  rw [← mp_pt (V := V) K (0 : Fin 3), ← mp_pt (V := V) K (1 : Fin 3), ← mp_pt (V := V) K (2 : Fin 3),
    es _ _ hx hy, es _ _ hxy hz, es _ _ hx hz, es _ _ hy hz]
  exact hu
end GlobalTheory.PlaceInt.ThetaInt
