-- Prove2me | solution 1 for GlobalTheory.IntLetterCoord.mem_range_of_letBC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:19:44.339871+00:00
-- url     : https://prove2.me/submissions/ca980307-5973-4c22-a83c-432dc36fbbe8

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_f6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArc
import Definitions.hex_45.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LieImgIffIsLieComb
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantLieBasisArcGroup
import Definitions.hex_82.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantArcEigenbasisFlatBaseChange
import Definitions.hex_6c.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_DegenerationDataBaseChangesExistPid
import Definitions.hex_c2.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TangentVectorsThetaSectionArcWitnessBaseChange
import Definitions.hex_0b.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MemRangeOfLetBC
import Theorems.hex_1e.hex_17.Thm_GlobalTheory_IntLetterCoord_mem_range_of_comb
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_61.hex_2c.Thm_GlobalTheory_ArcBaseChange_main
import Theorems.hex_ab.hex_53.Thm_GlobalTheory_ArcPull_IsBC_injective
import Theorems.hex_92.hex_d5.Thm_GlobalTheory_ArcQBC_baseChanges
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_55.hex_04.Thm_GlobalTheory_BasisUniv_comb_iff
import Theorems.hex_03.hex_bd.Thm_GlobalTheory_BasisUniv_eig_iff
import Theorems.hex_06.hex_7b.Thm_GlobalTheory_BasisUniv_exists_chart_of_pullback
import Theorems.hex_4a.hex_2d.Thm_GlobalTheory_BasisUniv_exists_lift
import Theorems.hex_79.hex_40.Thm_GlobalTheory_BasisUniv_isTangent_of_comb
import Theorems.hex_a3.hex_9b.Thm_GlobalTheory_ConstLie_exists_const_basis
import Theorems.hex_ab.hex_bc.Thm_GlobalTheory_ConstLie_main
import Theorems.hex_93.hex_d2.Thm_GlobalTheory_ConstLin_lieImg_iff_isLieComb
import Theorems.hex_85.hex_1b.Thm_GlobalTheory_ConstTanFormal_main
import Theorems.hex_ec.hex_19.Thm_GlobalTheory_ConstTanRed_main
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_ConstTan_fst_dualMapR
import Theorems.hex_cc.hex_d6.Thm_GlobalTheory_ConstTan_fst_jet
import Theorems.hex_65.hex_c6.Thm_GlobalTheory_ConstTan_snd_dualMapR
import Theorems.hex_a2.hex_36.Thm_GlobalTheory_ConstTan_snd_jet
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_df.hex_c6.Thm_GlobalTheory_EigFlat_eig_iff
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_7a.hex_d9.Thm_GlobalTheory_GermDiv_main
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_43.hex_2e.Thm_GlobalTheory_IntegerShiftSingle_main
import Theorems.hex_9e.hex_30.Thm_GlobalTheory_IntegralExpansionLocal_main
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_27.hex_94.Thm_GlobalTheory_IsSymplecticBasis_exists_lift
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_a1.hex_0c.Thm_GlobalTheory_LevelOneIdeal_main
import Theorems.hex_0a.hex_09.Thm_GlobalTheory_NilpotentLift_main
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_a9.hex_69.Thm_GlobalTheory_SecSpread_main
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_16.hex_b8.Thm_GlobalTheory_TorusExt_exists_lift
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_1a.hex_e6.Thm_GlobalTheory_UT_PullDescent_main
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_64.hex_b9.Thm_P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a
import Theorems.hex_67.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_Chart_comb_baseChange
import Theorems.hex_17.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieBasis_baseChange
import Theorems.hex_36.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieComb_iff
import Theorems.hex_e3.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_univChartLoc
import Theorems.hex_f1.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWO_exists_lift
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.ConstTan.fst_dualMapR
attribute [local simp] GlobalTheory.ConstTan.fst_jet
attribute [local simp] GlobalTheory.ConstTan.snd_dualMapR
attribute [local simp] GlobalTheory.ConstTan.snd_jet
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
open GlobalTheory GlobalTheory.IntLetterCoord
open Matrix GlobalTheory.BasisUniv
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
namespace GlobalTheory.IntLetterCoord
theorem _root_.solution (hL : Out.Laws) (hL₂ : Out.Laws2) (hU : Out.UnifBaseChangeSt) (hL₅ : Out.Laws5)
    {A K : Type} [CommRing A] [IsDomain A] [IsLocalRing A] [IsPrincipalIdealRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] {b : O →+* A} {b' : O →+* K}
    {a : ArcIn Dw l β A b} {a' : ArcIn Dw l β K b'}
    {p : Out.IsPullDeg (algebraMap A K) a.D₀ a'.D₀} (hp : InBC (algebraMap A K) a a' p)
    {χ : Sp (PowerSeries A) ⟶ Y.X} (W : Wit Y a χ)
    {ρ : (E →+* ℂ) → (𝓞 E →+* A)} {e : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Out.GtPt a.D₀ (epsR A)}
    (hB : ArcBasis W ρ e) (τ : E →+* ℂ) {e₁ : Fin (Dw.mult τ) → Out.GtPt a'.D₀ (epsR K)}
    (he : ∀ k, LetBC p (e τ k) (e₁ k)) {ν : Out.GtPt a.D₀ (epsR A)} {ν₁ e₂ : Out.GtPt a'.D₀ (epsR K)}
    (hν : GtTanR ν) (hν₁ : LetBC p ν ν₁) {y : Fin (Dw.mult τ) → K} (h₂ : GtComb y e₁ e₂) {x : K}
    (hx : GtComb ![x] ![e₂] ν₁) (k : Fin (Dw.mult τ)) : x * y k ∈ Set.range (algebraMap A K) := by
  have hG := hL.globalFns
  have hf : Function.Injective (algebraMap A K) := IsFractionRing.injective _ _
  obtain ⟨hW, -⟩ := (GlobalTheory.ArcQBC.baseChanges hL hL₂ hU hL₅ E H Dw l Xo c O β Y A K b a _ hf b' hp.1).2 a' p hp
  obtain ⟨W', hW'⟩ := hW χ W
  obtain ⟨m, -, hm, -⟩ := GlobalTheory.ArcBaseChange.main hL hL₂ E H Dw l Xo c O β Y A b a χ W K b' a' _ p W' hp hW'
  obtain ⟨v₀, hv₀, hB⟩ := hB
  obtain ⟨g, s, v, M, hev, hv, hcomb, hM⟩ := GlobalTheory.ConstLie.exists_const_basis hG E H Dw l Xo c O β Y A b a χ W
  have ex := GlobalTheory.ConstLie.main hG E H Dw l Xo c O β Y A b a χ W
  have ex' := GlobalTheory.ConstLie.main hG E H Dw l Xo c O β Y K b' a' _ W'
  have lin := GlobalTheory.ConstLin.lieImg_iff_isLieComb hG E H Dw l Xo c O β Y A b a χ W
  have lin' := GlobalTheory.ConstLin.lieImg_iff_isLieComb hG E H Dw l Xo c O β Y K b' a' _ W'
  have hsm : Smooth W.t.G.hom := W.t.semi.smooth
  have hmon : ∀ x, IsMonHom (W.t.act.act x) := W.t.act.hom
  obtain ⟨n, j, hy⟩ := Chart.univChartLoc W.t.G
  obtain ⟨n', j', hy'⟩ := exists_chart_of_pullback _ m.cart
  choose v' hv' using fun j => exists_lift _ m.cart (v j)
  have hb' : IsLieBasis v' := Chart.isLieBasis_baseChange _ m.cart hv hv'
  have coord : ∀ ξ ξ' w, GtTanR ξ → LieImg W ξ w → LetBC p ξ ξ' → ∃ (z : Fin g → A) (w' : epsR (PowerSeries K) ⟶ W'.t.G),
      IsLieComb (fun j => PowerSeries.C (R := A) (z j)) v w ∧ LieImg W' ξ' w' ∧
      IsLieComb (fun j => PowerSeries.C (R := K) (algebraMap A K (z j))) v' w' := fun ξ ξ' w ht hw hξ => by
    obtain ⟨z, hz, -⟩ := hcomb _ ht
    have h1 := (lin g z s ξ v w (fun i => (hev i).2) hz).1 hw
    obtain ⟨w', hw'⟩ := exists_lift _ m.cart w
    refine ⟨z, w', h1, hm _ _ w w' hξ hw hw', ?_⟩
    simpa only [PowerSeries.map_C] using Chart.comb_baseChange _ m.cart h1 hv' hw'
  choose U u hU₀ hu hU' using fun k => coord _ _ _ (((ex (e τ k)).2 _ (hv₀ τ k)).2 ((hB τ).1 k).1) (hv₀ τ k) (he k)
  obtain ⟨w, hw⟩ := (ex ν).1.exists
  obtain ⟨z, w', -, hw', hz'⟩ := coord _ _ _ hν hw hν₁
  obtain ⟨w₂, hw₂⟩ := (ex' e₂).1.exists
  have c₂ := (lin' _ y e₁ e₂ u w₂ hu h₂).1 hw₂
  have c₁ := (lin' _ ![x] ![e₂] ν₁ (fun _ => w₂) w' (fun i => by fin_cases i; exact hw₂) hx).1 hw'
  have d₂ : IsLieComb (∑ k, PowerSeries.C (R := K) (y k) • fun j => PowerSeries.C (R := K) (algebraMap A K (U k j)))
      v' w₂ := by
    have hc := (Chart.isLieComb_iff (∑ k, PowerSeries.C (R := K) (y k) •
      fun j => PowerSeries.C (R := K) (algebraMap A K (U k j))) v' _).2 rfl
    have := (comb_iff hy' hb' hU' hc _).2 rfl
    rwa [((Chart.isLieComb_iff _ _ _).1 this).trans ((Chart.isLieComb_iff _ _ _).1 c₂).symm] at hc
  have d₁ := (comb_iff hy' hb' (u := fun _ : Fin 1 => w₂) (fun _ => d₂) hz' _).1 c₁
  have hMR : ∀ x i, IsLieComb ((M x).map (PowerSeries.C (R := A)) i) v (v i ≫ W.t.act.act x) := hM
  have hUe : ∀ k x, U k ᵥ* M x = ρ τ x • U k := fun k x => by
    have := (eig_iff hy hv _ (hMR x) (hU₀ k) _).1 (((hB τ).1 k).2 x)
    funext j
    have := congrArg (PowerSeries.constantCoeff (R := A)) (congrFun this j)
    simpa [Matrix.vecMul, dotProduct] using this
  refine mem_range_of_comb M (fun x => ρ τ x) U hUe (fun s hs => ?_) z (fun k => x * y k) ?_ k
  · have hc : IsLieComb s v (Chart.prodPts s v) := (Chart.isLieComb_iff _ _ _).2 rfl
    have := (hB τ).2 _ (isTangent_of_comb hy hv.1 hc) (fun x => (eig_iff hy hv _ (hMR x) hc _).2 (hs x))
    simpa only [comb_iff hy hv hU₀ hc] using this
  · funext i
    have := congrArg (PowerSeries.constantCoeff (R := K)) (congrFun d₁ i)
    simpa [Finset.sum_apply, Finset.mul_sum, _root_.mul_assoc] using this
end GlobalTheory.IntLetterCoord
