-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.Transl.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:01:19.271898+00:00
-- url     : https://prove2.me/submissions/7769ce23-583e-4057-8cac-d62f996ecfe4

import Mathlib
import Definitions.hex_fb.hex_73.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SumMulFG
import Definitions.hex_be.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueUniqueBaseChangeStatement
import Definitions.hex_7b.hex_14.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueLineBundleSectionStatement
import Definitions.hex_b5.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TheoremOfCubeSectionValueStatement
import Definitions.hex_f3.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineBundlePullbackGeneratorStatement
import Definitions.hex_91.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteGroupSchemeSumExtensionStatement
import Definitions.hex_9b.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuesIdentityPowerRelationStatement
import Definitions.hex_ec.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionFieldExtensionExists
import Theorems.hex_24.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Transl_exists_mulGen
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_19.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_isLB
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_57.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsExist_exists_mulGen
import Theorems.hex_b7.hex_d2.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Transl_FG_sum_inv
import Theorems.hex_3e.hex_1a.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Transl_FG_sum_mul
import Theorems.hex_01.hex_da.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Transl_FG_sum_one
import Theorems.hex_9c.hex_5b.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Transl_FG_sum_pow
import Theorems.hex_43.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Transl_FG_sum_pull
import Theorems.hex_aa.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Transl_FG_v_const
import Theorems.hex_62.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Transl_FG_v_inv
import Theorems.hex_e2.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Transl_FG_v_mul
import Theorems.hex_5b.hex_85.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Transl_FG_v_one
import Theorems.hex_8f.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Transl_FG_v_pow
import Theorems.hex_37.hex_ad.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Transl_FG_v_pull
import Theorems.hex_20.hex_d6.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Transl_gc_spMap
import Theorems.hex_da.hex_8a.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Transl_left_pow
import Theorems.hex_61.hex_b6.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Transl_one_left
import Theorems.hex_4f.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Transl_sum_mulFG
import Theorems.hex_ab.hex_88.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Transl_sum_rigFG
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_f0.hex_1e.Thm_GlobalTheory_ThetaAct_exists_lin
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_7e.hex_d0.Thm_GlobalTheory_ThetaCompare_Reg_mul
import Theorems.hex_d9.hex_f5.Thm_GlobalTheory_ThetaCompare_Reg_pow
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_globalFns_holds
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_84.hex_1d.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Sl_Transl_spMap_comp__a117a75d90a8
import Theorems.hex_ea.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_ArithVariety_exists_chart_5599c818fd08
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dd.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_congr
import Theorems.hex_98.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_inv
import Theorems.hex_7e.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_mul
import Theorems.hex_41.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_pow
import Theorems.hex_bc.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_pull
import Theorems.hex_a1.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_cub
import Theorems.hex_dc.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_mul
import Theorems.hex_4c.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_pull
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_6b.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Th_Sym_mul
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_8d.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_up
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_4f.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_maps_iff
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.Ar.Sl.Transl.FG.sum_inv
attribute [local simp] GlobalTheory.CompanionTheory.Ar.Sl.Transl.FG.sum_mul
attribute [local simp] GlobalTheory.CompanionTheory.Ar.Sl.Transl.FG.sum_one
attribute [local simp] GlobalTheory.CompanionTheory.Ar.Sl.Transl.FG.sum_pow
attribute [local simp] GlobalTheory.CompanionTheory.Ar.Sl.Transl.FG.sum_pull
attribute [local simp] GlobalTheory.CompanionTheory.Ar.Sl.Transl.FG.v_inv
attribute [local simp] GlobalTheory.CompanionTheory.Ar.Sl.Transl.FG.v_one
attribute [local simp] GlobalTheory.CompanionTheory.Ar.Sl.Transl.sum_rigFG
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.Transl
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.Transl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.CompanionTheory.Ar.Sl.Transl
theorem _root_.solution (D : PPData H L) (th : Out.H0 D.t.PP.L 1) (m : ℕ) (hm : 1 ≤ m)
    {L' : Type} [Field L'] [NumberField L'] [Algebra L L'] (D' : PPData H L') (e : D.Ext D')
    (x : Over.mk (spMap (algebraMap (𝓞 L') L') ≫ spMap (algebraMap (𝓞 L) (𝓞 L'))) ⟶ D.t.G) (hx : x ^ m = 1)
    (W : FG D.t.PP.L D.t.G.left)
    (hW : ∀ (U : Type) [CommGroup U] (h : (D.t.G.left ⟶ D.t.G.left) → U),
      W.sum U h = h ((𝟙 D.t.G : D.t.G ⟶ D.t.G) ^ m).left * (h (𝟙 D.t.G.left) ^ (m ^ 2))⁻¹)
    (e₀ : FG D.t.PP.L (Sp L'))
    (he₀ : ∀ (U : Type) [CommGroup U] (h : (Sp L' ⟶ D.t.G.left) → U), e₀.sum U h = h x.left)
    (hN : ∀ (Z : Scheme.{0}) (r : Z ⟶ Sp L') (z : Z) (J), Good D.t.PP.L z J →
      e₀.v r z J ^ (m ^ 2) * W.v (r ≫ x.left) z J *
        (W.v (r ≫ (1 : Over.mk (spMap (algebraMap (𝓞 L') L') ≫ spMap (algebraMap (𝓞 L) (𝓞 L'))) ⟶ D.t.G).left) z J)⁻¹ *
        ((rigFG D.t.PP).v (r ≫ spMap (algebraMap (𝓞 L') L') ≫ spMap (algebraMap (𝓞 L) (𝓞 L'))) z J ^ (m ^ 2))⁻¹ = 1) :
    ∃ (s : Out.H0 D'.t.PP.L (m ^ 2)) (d : 𝓞 L'), d ≠ 0 ∧ ∀ (F : Type) [Field F] (f : L' →+* F)
      (y : Over.mk (spMap (f.comp (algebraMap (𝓞 L') L'))) ⟶ D'.t.G) (b : Sp F ⟶ Sp (𝓞 L)) (xF yF : Over.mk b ⟶ D.t.G)
      (N : ℕ) (T T' : F), xF.left = spMap f ≫ x.left → yF.left = y.left ≫ e.φ → TorsVal D'.t.PP s y N T →
      TorsVal D.t.PP th (xF * yF ^ m) (N * m) T' → T ^ (m ^ 2) = f (d : L') ^ ((N * m) ^ 2) * T' := by
  classical
  obtain ⟨wI, hwI, hrig, -⟩ := e.lin
  have hPw := (isGen_iff wI).1 hwI
  have hL := D.t.PP.isLB
  have hL' := D'.t.PP.isLB
  have hY := D'.m.cart.1
  have habel : IsAbelianScheme D'.tK.G := ⟨inferInstance, D'.tK.semi.smooth, D'.princ.1, D'.tK.semi.geomConnected⟩
  have hp := (GlobalTheory.globalFns_holds _ D'.tK.G habel).2
  let Tb : Over (Sp (𝓞 L')) := Over.mk (D'.m.φ ≫ D'.t.G.hom)
  let a' : Tb ⟶ D'.t.G := Over.homMk D'.m.φ rfl
  let T₀ : Over (Sp (𝓞 L)) := Over.mk (Tb.hom ≫ spMap (algebraMap (𝓞 L) (𝓞 L')))
  let a : T₀ ⟶ D.t.G := pushPt e.cart.1.w a'
  let ρx : T₀ ⟶ Over.mk (spMap (algebraMap (𝓞 L') L') ≫ spMap (algebraMap (𝓞 L) (𝓞 L'))) := Over.homMk D'.tK.G.hom (by
    show D'.tK.G.hom ≫ _ ≫ _ = (D'.m.φ ≫ D'.t.G.hom) ≫ _
    rw [hY.w, Category.assoc])
  let xY : T₀ ⟶ D.t.G := ρx ≫ x
  have hxY : xY ^ m = 1 := by
    rw [← MonObj.comp_pow, hx, MonObj.comp_one]
  obtain ⟨v, hvs, hv1⟩ := exists_lin D.t.cub xY a m hxY
  let ψ : T₀ ⟶ D.t.G := xY * a ^ m
  let u : FG D.t.PP.L D'.tK.G.left := (((v.mul (W.pull a.left)).mul (e₀.pull D'.tK.G.hom)).mul
    (W.pull (1 : T₀ ⟶ D.t.G).left).inv).mul (((rigFG D.t.PP).pull T₀.hom).pow (m ^ 2)).inv
  have hu : ∀ (U : Type) [CommGroup U] (h : (D'.tK.G.left ⟶ D.t.G.left) → U),
      u.sum U h = h ψ.left * (h (D'.m.φ ≫ e.φ) ^ (m ^ 2))⁻¹ := by
    intro U _ h
    simp only [u, FG.sum_mul, FG.sum_inv, FG.sum_pow, FG.sum_pull, hvs, hW, he₀, sum_rigFG, left_pow, Category.comp_id]
    rw [one_pow, ← one_left]
    have e₁ : h (D'.tK.G.hom ≫ x.left) = h xY.left := rfl
    have e₂ : h a.left = h (D'.m.φ ≫ e.φ) := rfl
    rw [e₁, ← e₂]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_pow]
    abel
  have : CompactSpace D'.t.G.left := by
    have := D'.t.semi.quasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace D'.t.G.hom
  have : QuasiSeparatedSpace D'.t.G.left := by
    have := D'.t.semi.separated
    exact quasiSeparatedSpace_of_quasiSeparated D'.t.G.hom
  obtain ⟨s, t, ht, hs⟩ := exists_sec_of_gen (nonZeroDivisors (𝓞 L')) hY hPw hL hL' th ψ.left (m ^ 2) u hu
  refine ⟨s, t, nonZeroDivisors.ne_zero ht, ?_⟩
  intro F _ f y b xF yF N T T' hxF hyF hT hT'

  have hbc := spMap_comp' f (algebraMap (𝓞 L') L')
  obtain rfl : b = spMap (f.comp (algebraMap (𝓞 L') L')) ≫ spMap (algebraMap (𝓞 L) (𝓞 L')) := by
    have h1 : xF.left ≫ D.t.G.hom = b := Over.w xF
    have h2 : x.left ≫ D.t.G.hom = _ := Over.w x
    rw [← h1, hxF, Category.assoc, h2, hbc, Category.assoc]
    rfl
  have lift₁ : ∀ q : Sp F ⟶ D'.t.G.left, q ≫ D'.t.G.hom = spMap (f.comp (algebraMap (𝓞 L') L')) →
      ∃ p : Sp F ⟶ D'.tK.G.left, p ≫ D'.m.φ = q ∧ p ≫ D'.tK.G.hom = spMap f := fun q hq =>
    ⟨hY.lift q (spMap f) (hq.trans hbc), hY.lift_fst _ _ _, hY.lift_snd _ _ _⟩
  let one' : Over.mk (spMap (f.comp (algebraMap (𝓞 L') L'))) ⟶ D'.t.G := 1
  obtain ⟨p, hp1, hp2⟩ := lift₁ y.left (Over.w y)
  obtain ⟨p₀, hp₀1, hp₀2⟩ := lift₁ one'.left (Over.w one')
  obtain ⟨px, hpx1, hpx2⟩ := lift₁ (e.cart.1.lift xF.left (spMap (f.comp (algebraMap (𝓞 L') L'))) (Over.w xF))
    (e.cart.1.lift_snd _ _ _)
  have hpx3 : px ≫ D'.m.φ ≫ e.φ = xF.left := by
    rw [← Category.assoc, hpx1]; exact e.cart.1.lift_fst _ _ _
  let ρ : ∀ q : Sp F ⟶ D'.tK.G.left, q ≫ D'.tK.G.hom = spMap f →
      (Over.mk (spMap (f.comp (algebraMap (𝓞 L') L')) ≫ spMap (algebraMap (𝓞 L) (𝓞 L'))) ⟶ T₀) :=
    fun q hq => Over.homMk q (by
      show q ≫ (D'.m.φ ≫ D'.t.G.hom) ≫ _ = _
      rw [hY.w, Category.assoc, ← Category.assoc q, hq, hbc, Category.assoc]
      rfl)
  have hρx : ∀ q hq, ρ q hq ≫ xY = xF := fun q hq => Over.OverMorphism.ext (by
    show q ≫ D'.tK.G.hom ≫ x.left = xF.left
    rw [← Category.assoc, hq, hxF])
  have hone : one'.left ≫ e.φ = (1 : Over.mk (spMap (f.comp (algebraMap (𝓞 L') L')) ≫ spMap (algebraMap (𝓞 L) (𝓞 L'))) ⟶ D.t.G).left :=
    congrArg (fun q => q.left) (map_one (pushHom e.cart (Over.mk (spMap (f.comp (algebraMap (𝓞 L') L'))))))
  have hρa : ρ p hp2 ≫ a = yF := Over.OverMorphism.ext (by
    show p ≫ D'.m.φ ≫ e.φ = yF.left
    rw [← Category.assoc, hp1, hyF])
  have hρa₀ : ρ p₀ hp₀2 ≫ a = 1 := Over.OverMorphism.ext (by
    show p₀ ≫ D'.m.φ ≫ e.φ = _
    rw [← Category.assoc, hp₀1, hone])
  have hρax : ρ px hpx2 ≫ a = xF := Over.OverMorphism.ext hpx3
  have hxFm : xF ^ m = 1 := by
    rw [← hρx p hp2, ← MonObj.comp_pow, hxY, MonObj.comp_one]
  have hyN : y ^ N = 1 := hT.2.1
  have hN1 : 1 ≤ N := hT.1
  have hyFN : yF ^ N = 1 := by
    have h1 : pushPt e.cart.1.w y = yF := Over.OverMorphism.ext hyF.symm
    have h2 := map_pow (pushHom e.cart (Over.mk (spMap (f.comp (algebraMap (𝓞 L') L'))))) y N
    have h3 := map_one (pushHom e.cart (Over.mk (spMap (f.comp (algebraMap (𝓞 L') L')))))
    rw [hyN, h3] at h2
    rw [← h1]
    exact h2.symm
  let z : Sp F := (⊥ : PrimeSpectrum F)
  choose J hJ using fun χ : Sp F ⟶ D.t.G.left => exists_chart hL (χ z)
  choose J' hJ' using fun χ : Sp F ⟶ D'.t.G.left => exists_chart hL' (χ z)
  have hJg : Good D.t.PP.L z J := hJ
  have hJg' : Good D'.t.PP.L z J' := hJ'
  obtain ⟨wk, hwk, E1⟩ := torsVal_val D.t.PP th (xF * yF ^ m) (N * m) T' hT' z J hJg
  obtain ⟨wn', hwn', E2⟩ := torsVal_val D'.t.PP s y N T hT z J' hJg'
  obtain ⟨t₁, ht₁, hv₁⟩ := exists_up hPw hL hL' wn' hwn'
  obtain ⟨wm2, hwm2⟩ := exists_mulGen D th (m ^ 2) (Nat.one_le_pow _ _ hm)
  obtain ⟨wn, hwn⟩ := exists_mulGen D th N hN1

  let tF : FG D.t.PP.L D'.t.G.left := ⟨Fin 2, _, _, t₁, ht₁⟩
  have tFs : ∀ (U : Type) [CommGroup U] (h : (D'.t.G.left ⟶ D.t.G.left) → U), tF.sum U h =
      h (((𝟙 D'.t.G : D'.t.G ⟶ D'.t.G) ^ N).left ≫ e.φ) * (h (𝟙 D'.t.G.left ≫ e.φ) ^ (N ^ 2))⁻¹ := fun U _ h => by
    show ∏ k : Fin 2, h ((![((𝟙 D'.t.G : D'.t.G ⟶ D'.t.G) ^ N).left, 𝟙 D'.t.G.left] : Fin 2 → _) k ≫ e.φ) ^
      (![1, -((N : ℤ) ^ 2)] : Fin 2 → ℤ) k = _
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zpow_one, zpow_neg]
    norm_cast
  have haN : D'.m.φ ≫ ((𝟙 D'.t.G : D'.t.G ⟶ D'.t.G) ^ N).left ≫ e.φ = (a ^ N).left := by
    rw [← Category.assoc]
    have h1 : D'.m.φ ≫ ((𝟙 D'.t.G : D'.t.G ⟶ D'.t.G) ^ N).left = (a' ^ N).left := left_pow a' N
    rw [h1]
    exact congrArg (fun q => q.left) (map_pow (pushHom e.cart Tb) a' N)
  have haa : D'.m.φ ≫ 𝟙 D'.t.G.left ≫ e.φ = a.left := by
    rw [Category.id_comp]; rfl
  have haa' : D'.m.φ ≫ e.φ = a.left := rfl
  have hψ : ψ ^ (N * m) = (a ^ N) ^ (m ^ 2) := by
    show (xY * a ^ m) ^ (N * m) = _
    rw [mul_pow, mul_comm N m, pow_mul xY, hxY, one_pow, _root_.one_mul, ← pow_mul, ← pow_mul]
    congr 1
    ring
  let g₁ : FG D.t.PP.L D'.tK.G.left := ((((mulFG wk hwk).pull ψ.left).mul (u.pow ((N * m) ^ 2))).mul
    ((tF.pull D'.m.φ).pow ((m ^ 2) ^ 2)).inv).mul ((mulFG wm2 hwm2).pull (a ^ N).left).inv
  have g₁s : ∀ (U : Type) [CommGroup U] (h : (D'.tK.G.left ⟶ D.t.G.left) → U), g₁.sum U h = 1 := by
    intro U _ h
    simp only [g₁, FG.sum_mul, FG.sum_inv, FG.sum_pow, FG.sum_pull, sum_mulFG, tFs, hu, left_pow, Category.comp_id,
      haN, haa, haa', hψ]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_pow, ofMul_one]
    module
  let g₂ : FG D.t.PP.L D'.tK.G.left := (((mulFG wk hwk).pull a.left).mul ((W.pull a.left).pow (N ^ 2)).inv).mul
    ((mulFG wn hwn).pull (a ^ m).left).inv
  have g₂s : ∀ (U : Type) [CommGroup U] (h : (D'.tK.G.left ⟶ D.t.G.left) → U), g₂.sum U h = 1 := by
    intro U _ h
    have e₃ : (a ^ m) ^ N = a ^ (N * m) := by rw [← pow_mul, mul_comm]
    simp only [g₂, FG.sum_mul, FG.sum_inv, FG.sum_pow, FG.sum_pull, sum_mulFG, hW, left_pow, Category.comp_id, e₃]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_pow, ofMul_one]
    module
  have R1' := g₁.v_const hL g₁s D'.tK.G.hom hp (hp2.trans hp₀2.symm) hJg
  have R2' := g₂.v_const hL g₂s D'.tK.G.hom hp (hpx2.trans hp₀2.symm) hJg
  simp only [g₁, FG.v_mul hJg, FG.v_inv, FG.v_pow hJg, FG.v_pull hJg] at R1'
  simp only [g₂, FG.v_mul hJg, FG.v_inv, FG.v_pow hJg, FG.v_pull hJg] at R2'

  let o := (1 : Over.mk (spMap (f.comp (algebraMap (𝓞 L') L')) ≫ spMap (algebraMap (𝓞 L) (𝓞 L'))) ⟶ D.t.G).left
  have pz : p ≫ ψ.left = (xF * yF ^ m).left := by
    have h1 : ρ p hp2 ≫ ψ = xF * yF ^ m := by
      show ρ p hp2 ≫ (xY * a ^ m) = _
      rw [MonObj.comp_mul, MonObj.comp_pow, hρx p hp2, hρa]
    exact congrArg (fun q => q.left) h1
  have p0z : p₀ ≫ ψ.left = xF.left := by
    have h1 : ρ p₀ hp₀2 ≫ ψ = xF := by
      show ρ p₀ hp₀2 ≫ (xY * a ^ m) = _
      rw [MonObj.comp_mul, MonObj.comp_pow, hρx p₀ hp₀2, hρa₀, one_pow, _root_.mul_one]
    exact congrArg (fun q => q.left) h1
  have paN : p ≫ (a ^ N).left = o := by
    have h1 : ρ p hp2 ≫ a ^ N = 1 := by rw [MonObj.comp_pow, hρa, hyFN]
    exact congrArg (fun q => q.left) h1
  have p0aN : p₀ ≫ (a ^ N).left = o := by
    have h1 : ρ p₀ hp₀2 ≫ a ^ N = 1 := by rw [MonObj.comp_pow, hρa₀, one_pow]
    exact congrArg (fun q => q.left) h1
  have pxam : px ≫ (a ^ m).left = o := by
    have h1 : ρ px hpx2 ≫ a ^ m = 1 := by rw [MonObj.comp_pow, hρax, hxFm]
    exact congrArg (fun q => q.left) h1
  have p0am : p₀ ≫ (a ^ m).left = o := by
    have h1 : ρ p₀ hp₀2 ≫ a ^ m = 1 := by rw [MonObj.comp_pow, hρa₀, one_pow]
    exact congrArg (fun q => q.left) h1
  have pxa : px ≫ a.left = xF.left := hpx3
  have p0a : p₀ ≫ a.left = o := congrArg (fun q => q.left) hρa₀
  have p01 : p₀ ≫ (1 : T₀ ⟶ D.t.G).left = o := by
    have h1 : ρ p₀ hp₀2 ≫ (1 : T₀ ⟶ D.t.G) = 1 := MonObj.comp_one _
    exact congrArg (fun q => q.left) h1
  have p0T : p₀ ≫ T₀.hom = spMap (f.comp (algebraMap (𝓞 L') L')) ≫ spMap (algebraMap (𝓞 L) (𝓞 L')) := Over.w (ρ p₀ hp₀2)
  rw [pz, p0z, paN, p0aN, hp1, hp₀1] at R1'
  rw [pxa, p0a, pxam, p0am] at R2'
  have R1 := mul_right_cancel R1'
  have hv0 : v.v p₀ z J = 1 := hv1 _ (ρ p₀ hp₀2) z J hJg hρa₀
  have hu0 : u.v p₀ z J = e₀.v (spMap f) z J *
      ((rigFG D.t.PP).v (spMap (f.comp (algebraMap (𝓞 L') L')) ≫ spMap (algebraMap (𝓞 L) (𝓞 L'))) z J ^ (m ^ 2))⁻¹ := by
    simp only [u, FG.v_mul hJg, FG.v_inv, FG.v_pow hJg, FG.v_pull hJg]
    rw [hv0, p0a, p01, p0T, hp₀2, _root_.one_mul, mul_right_comm (W.v o z J), _root_.mul_inv_cancel, _root_.one_mul]
  have HN := hN (Sp F) (spMap f) z J hJg
  have o1 : spMap f ≫ (1 : Over.mk (spMap (algebraMap (𝓞 L') L') ≫ spMap (algebraMap (𝓞 L) (𝓞 L'))) ⟶ D.t.G).left = o := by
    show _ = (1 : Over.mk (spMap (f.comp (algebraMap (𝓞 L') L')) ≫ spMap (algebraMap (𝓞 L) (𝓞 L'))) ⟶ D.t.G).left
    rw [one_left, one_left]
    simp only [Over.mk_hom, hbc, Category.assoc]
  rw [← hxF, o1, ← Category.assoc, ← hbc] at HN

  have R2 : (mulFG wk hwk).v xF.left z J * W.v o z J ^ (N ^ 2) = (mulFG wk hwk).v o z J * W.v xF.left z J ^ (N ^ 2) := by
    have h1 := mul_right_cancel R2'
    apply Additive.ofMul.injective
    have h2 := congrArg Additive.ofMul h1
    simp only [ofMul_mul, ofMul_inv, ofMul_pow] at h2 ⊢
    linear_combination (norm := abel) h2
  have upv : ∀ r : Sp F ⟶ D'.t.G.left, val t₁ r z J =
      gw wI (r ≫ ((𝟙 D'.t.G : D'.t.G ⟶ D'.t.G) ^ N).left) z (J ((r ≫ ((𝟙 D'.t.G : D'.t.G ⟶ D'.t.G) ^ N).left) ≫ e.φ))
        (J' (r ≫ ((𝟙 D'.t.G : D'.t.G ⟶ D'.t.G) ^ N).left)) *
      (gw wI r z (J (r ≫ e.φ)) (J' r) ^ (N ^ 2))⁻¹ * val wn' r z J' := by
    intro r
    have h1 := hv₁ (Sp F) r z _ _ (hJg.mem _ r) (hJg'.mem _ r)
    refine h1.trans (congrArg₂ (· * ·) ?_ rfl)
    rw [pw, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zpow_one, zpow_neg, Category.comp_id, Category.assoc]
    norm_cast
  have hyl : y.left ≫ ((𝟙 D'.t.G : D'.t.G ⟶ D'.t.G) ^ N).left = one'.left := by rw [left_pow, hyN]
  have h1l : one'.left ≫ ((𝟙 D'.t.G : D'.t.G ⟶ D'.t.G) ^ N).left = one'.left := by
    rw [left_pow, show one' ^ N = one' from one_pow N]
  have hA := upv y.left
  have hB := upv one'.left
  rw [hyl] at hA
  rw [h1l] at hB
  have hP := (maps_iff wI _ (fun _ => eSec D.t.G) _ D'.t.PP.rig D.t.PP.rig e.cm.e _
    (rigPull_le e.cm.F e.cm.e e.cm.e_comm D.t.PP.L) (fun _ => rfl)).1 hrig
  have q₁ : spMap (f.comp (algebraMap (𝓞 L') L')) ≫ eSec D'.t.G = one'.left :=
    (one_left (G := D'.t.G) (Over.mk (spMap (f.comp (algebraMap (𝓞 L') L'))))).symm
  have q₂ : (spMap (f.comp (algebraMap (𝓞 L') L')) ≫ spMap (algebraMap (𝓞 L) (𝓞 L'))) ≫ eSec D.t.G = one'.left ≫ e.φ :=
    (hone.trans (one_left (G := D.t.G) (Over.mk (spMap (f.comp (algebraMap (𝓞 L') L')) ≫ spMap (algebraMap (𝓞 L) (𝓞 L')))))).symm
  have hR := hP (Sp F) (spMap (f.comp (algebraMap (𝓞 L') L'))) z
    (fun _ => J ((spMap (f.comp (algebraMap (𝓞 L') L')) ≫ spMap (algebraMap (𝓞 L) (𝓞 L'))) ≫ eSec D.t.G))
    (fun _ => J' (spMap (f.comp (algebraMap (𝓞 L') L')) ≫ eSec D'.t.G))
    (fun _ => by
      have h1 := hJg ((spMap (f.comp (algebraMap (𝓞 L') L')) ≫ spMap (algebraMap (𝓞 L) (𝓞 L'))) ≫ eSec D.t.G)
      rw [q₂, ← q₁] at h1
      rw [q₂, ← q₁]
      exact h1)
    (fun _ => hJg' _)
  have hS := hs (Sp F) p z J J' hJg hJg'
  have hc : p ≫ D'.m.φ ≫ D'.t.G.hom = spMap (f.comp (algebraMap (𝓞 L') L')) := by
    rw [← Category.assoc, hp1]; exact Over.w y
  rw [hc, gc_spMap, hp1, pz] at hS
  rw [e.base] at hR
  let bo : ((Sp F).presheaf.stalk z)ˣ := gw wI (Y := Sp F) one'.left z (J (one'.left ≫ e.φ)) (J' one'.left)
  let bz : ((Sp F).presheaf.stalk z)ˣ := gw wI (Y := Sp F) y.left z (J (y.left ≫ e.φ)) (J' y.left)
  have hRv : (rigFG D.t.PP).v (spMap (f.comp (algebraMap (𝓞 L') L')) ≫ spMap (algebraMap (𝓞 L) (𝓞 L'))) z J =
      bo * val (Z := Sp F) D'.t.PP.rig (spMap (f.comp (algebraMap (𝓞 L') L'))) z J' := by
    refine hR.trans (congrArg₂ (· * ·) ?_ rfl)
    rw [Fintype.prod_unique, zpow_one]
    show gw wI _ z (J _) (J' _) = _
    rw [q₁, q₂]
  have key := transl_algebra m N (toStk z T) (toStk z T') (sval (Z := Sp F) th (xF * yF ^ m).left z J)
    (sval (Z := Sp F) s y.left z J') (toStk z (f (t : L')))
    ((mulFG wk hwk).v o z J) ((mulFG wk hwk).v (xF * yF ^ m).left z J) ((mulFG wk hwk).v xF.left z J) (W.v o z J)
    (W.v xF.left z J) (val t₁ y.left z J) (val t₁ one'.left z J) (u.v p z J) (u.v p₀ z J) (e₀.v (spMap f) z J)
    ((rigFG D.t.PP).v (spMap (f.comp (algebraMap (𝓞 L') L')) ≫ spMap (algebraMap (𝓞 L) (𝓞 L'))) z J)
    (val (Z := Sp F) D'.t.PP.rig (spMap (f.comp (algebraMap (𝓞 L') L'))) z J')
    (val (Z := Sp F) wn' one'.left z J') (val (Z := Sp F) wn' y.left z J') bo bz
    (by have h := E1; simp only [pow_one] at h; exact h) E2 hA hB hRv hS R1 R2 hu0 HN
  apply (toStk z).injective
  rw [map_pow, map_mul, map_pow]
  exact key
end GlobalTheory.CompanionTheory.Ar.Sl.Transl
