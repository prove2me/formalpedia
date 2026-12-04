-- Prove2me | solution 1 for GlobalTheory.ArcQ.NormalForm.exists_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:53:11.284868+00:00
-- url     : https://prove2.me/submissions/c5e880b8-cd31-48d0-a953-b232cf4cbfa2

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_7c.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArcTheta
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
import Definitions.hex_fb.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTangentOfIsLieImage
import Definitions.hex_93.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeExistsUniqueOfSamePoint
import Definitions.hex_0a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsTangentModuleUniversalGroupStatement
import Definitions.hex_26.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsOpenImmersionJKPowerSeries
import Definitions.hex_fb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsIntegralElemOfIsAlgebraicInt
import Definitions.hex_31.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameChangeExistsUniqueInvertible
import Definitions.hex_ef.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameChangeComposeInvertBaseChangeTriangularStatement
import Definitions.hex_70.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArcStatement
import Definitions.hex_1f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LieImgIffIsLieCombStatement
import Definitions.hex_db.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaGeneratorEqRootOfUnityMulStatement
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNormalFormArcDatumFramedPointRootOfUnity
import Theorems.hex_bc.hex_f7.Thm_GlobalTheory_ArcQ_NormalForm_ExFr_tan_iff
import Theorems.hex_b0.hex_5b.Thm_GlobalTheory_ArcQ_NormalForm_ExFr_exists_lift
import Theorems.hex_53.hex_11.Thm_GlobalTheory_ArcQ_NormalForm_ExFr_comb_iff
import Theorems.hex_22.hex_f5.Thm_GlobalTheory_ArcQ_NormalForm_exists_gtComb
import Theorems.hex_56.hex_4c.Thm_GlobalTheory_ArcQ_NormalForm_tangent_parts
import Theorems.hex_5e.hex_86.Thm_GlobalTheory_ArcQ_NormalForm_exists_baseChange
import Theorems.hex_af.hex_08.Thm_GlobalTheory_ArcQ_NormalForm_isLieComb_baseChange
import Theorems.hex_f8.hex_4c.Thm_GlobalTheory_ArcQ_NormalForm_isTangent_baseChange
import Theorems.hex_55.hex_14.Thm_GlobalTheory_ArcQ_NormalForm_exists_reads
import Theorems.hex_b2.hex_3f.Thm_GlobalTheory_ArcQ_NormalForm_exists_isoMaps
import Theorems.hex_c7.hex_9c.Thm_GlobalTheory_ArcQ_NormalForm_isoMaps_scale
import Theorems.hex_d3.hex_4a.Thm_GlobalTheory_ArcQ_NormalForm_eq_of_isCombAt
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_96.hex_3a.Thm_GlobalTheory_ArcQ_frChg_exists_unique_units
import Theorems.hex_08.hex_b9.Thm_GlobalTheory_AutFin_Acts_comp
import Theorems.hex_16.hex_59.Thm_GlobalTheory_ConstLin_exists_reads
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_ConstTan_fst_dualMapR
import Theorems.hex_cc.hex_d6.Thm_GlobalTheory_ConstTan_fst_jet
import Theorems.hex_65.hex_c6.Thm_GlobalTheory_ConstTan_snd_dualMapR
import Theorems.hex_a2.hex_36.Thm_GlobalTheory_ConstTan_snd_jet
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_00.hex_a4.Thm_GlobalTheory_Frames_ChgOf_secBC_id_iff
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_41.hex_dd.Thm_GlobalTheory_T_exists_unique_constant_tangent_vectors_along_arc
import Theorems.hex_6a.hex_f1.Thm_GlobalTheory_T_frameChange_compose_invert_baseChange_triangular
import Theorems.hex_d7.hex_7e.Thm_GlobalTheory_T_lieImg_iff_isLieComb_of_gtComb
import Theorems.hex_4f.hex_29.Thm_GlobalTheory_T_theta_generator_eq_rootOfUnity_mul_alt
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_69.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubCancel
import Theorems.hex_76.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubComp
import Theorems.hex_d9.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabCancel
import Theorems.hex_6d.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ConstTan.fst_dualMapR
attribute [local simp] GlobalTheory.ConstTan.fst_jet
attribute [local simp] GlobalTheory.ConstTan.snd_dualMapR
attribute [local simp] GlobalTheory.ConstTan.snd_jet
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.NormalForm
open MonoidalCategory CartesianMonoidalCategory MonObj
namespace GlobalTheory.ArcQ.NormalForm
theorem _root_.solution (hL : Out.Laws) (hL2 : Out.Laws2) {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
    {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
    {Y : Model Xo c β} (hj : Mono Y.j) {K : Type} [Field K] {b : O →+* K} {a : ArcIn Dw l β K b}
    {χ : Sp (PowerSeries K) ⟶ Y.X} (W : Wit Y a χ)
    (e : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Out.GtPt a.D₀ (epsR K)) (th : a.D₀.P.L.Sec)
    {S : Type} [CommRing S] [IsDomain S] [Algebra c.F S] (f : PowerSeries K →+* S)
    (X : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) S) (hX : ∀ τ, IsUnit (X τ).det) (yF : FrPt Xo c S)
    (z : Sp S ⟶ Xo.XF c) (hz : z ≫ Y.j = spMap f ≫ χ) (hzx : z ≫ pullback.fst _ _ = yF.x)
    (v : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → (epsR (PowerSeries K) ⟶ W.t.G)) (hv : ∀ τ k, LieImg W (e τ k) (v τ k))
    (hvS : ∀ τ i, ∃ vS : Fin (Dw.mult τ) → (Sp (DualNumber S) ⟶ Xo.univ.t.G.left),
      (∀ k, ∃ v'' : Sp (DualNumber S) ⟶ Y.oF.t.G.left,
        v'' ≫ Y.m.φ = spMap (dualMap f) ≫ (v τ k).left ≫ W.m.φ ∧ vS k = v'' ≫ Y.m0.toSABMap.φ) ∧
      IsCombAt yF.x vS (X τ i) (yF.u τ i))
    (θ : LB.Sec W.t.PP.L) (hθ : ThetaOf W th θ) (t : SAB H (Sp S)) (m1 : SABMap t Xo.univ.t yF.x)
    (m2 : SABMap t W.t (spMap f)) (w1 : LB.Iso t.PP.L (Xo.univ.t.PP.L.pull m1.φ))
    (w2 : LB.Iso t.PP.L (W.t.PP.L.pull m2.φ)) (σ' : LB.Sec t.PP.L) (s1 : LB.Sec (Xo.univ.t.PP.L.pull m1.φ))
    (θ2 : LB.Sec (W.t.PP.L.pull m2.φ)) (r1 : RigIso m1 w1) (r2 : RigIso m2 w2) (i1 : IsoMaps w1 σ' s1)
    (i2 : IsoMaps w2 σ' θ2) (ps : PullSec m2.φ θ θ2) (hg : Reads m1 yF.s s1) :
    ∃ (ζ : S) (N : ℕ) (y₀ : FrPt Xo c S), 0 < N ∧ ζ ^ N = 1 ∧ FrChg X ζ y₀ yF ∧
      ((∀ τ k, GtTanR (e τ k)) → IsArcFr W e th f y₀) ∧
      ∃ e₀ : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Out.GtPt a.D₀ (epsR K),
        (∀ τ k, GtComb (Pi.single k (1 : K)) (e τ) (e₀ τ k)) ∧ IsArcFr W e₀ th f y₀ := by
  have : CharZero S := charZero_of_injective_ringHom (algebraMap c.F S).injective
  let : Algebra ℚ S := ((algebraMap c.F S).comp (algebraMap ℚ c.F)).toAlgebra
  have hm : Mono Y.m.φ := Y.m.cart.1.mono_fst_of_mono hj
  obtain ⟨n, hn⟩ := sabComp pullCubComp E H _ _ _ _ _ _ _ _ W.m m2
  have cancel : ∀ (p : Sp S ⟶ Y.X) (_ : z ≫ Y.j = p) (n : SABMap t Y.t p),
      ∃ m' : SABMap t Y.oF.t z, n.φ = m'.φ ≫ Y.m.φ := by
    intro p hp n; subst hp; exact sabCancel pullCubCancel E H _ _ _ _ _ _ _ _ Y.m n
  obtain ⟨φ, hφ⟩ := cancel _ hz n
  obtain ⟨m, hm0⟩ : ∃ m : SABMap t Xo.univ.t yF.x, m.φ = φ.φ ≫ Y.m0.toSABMap.φ := by
    rw [← hzx]; exact sabComp pullCubComp E H _ _ _ _ _ _ _ _ Y.m0.toSABMap φ
  obtain ⟨w, gw', rw', -⟩ := m.lin
  obtain ⟨s₁, hs₁⟩ := exists_reads m yF.s
  obtain ⟨σ₁, hσ₁⟩ := exists_isoMaps w gw' Xo.univ.t.PP.isLB t.PP.isLB s₁
  obtain ⟨ξ, N, hN, hξ, hσξ⟩ := GlobalTheory.T.theta_generator_eq_rootOfUnity_mul_alt hL hL2 E H Dw l Xo c S t yF.x m m1 w w1 σ₁ σ' s₁ s1 yF.s yF.gen
    ⟨gw', rw'⟩ r1 hσ₁ i1 hs₁ hg
  have hζ : ξ * ξ ^ (N - 1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel hN, hξ]
  obtain ⟨y₀, hy₀⟩ := (GlobalTheory.ArcQ.frChg_exists_unique_units E H Dw l Xo c _ (fun τ => (X τ)⁻¹) ξ yF).1
    (fun τ => Matrix.isUnit_nonsing_inv_det _ (hX τ)) (IsUnit.of_mul_eq_one _ hζ)
  have hchg : FrChg X (ξ ^ (N - 1)) y₀ yF := by
    obtain ⟨c1, c2, -⟩ := GlobalTheory.T.frameChange_compose_invert_baseChange_triangular E H Dw l Xo c S
    refine (c1 _ _ _ _ _ _ _ hy₀).2 ?_
    rw [mul_comm, hζ, funext fun τ => Matrix.mul_nonsing_inv _ (hX τ)]
    exact c2 yF
  obtain ⟨x₀, xo, u₀, tan₀, eig₀, bas₀, s₀, gen₀⟩ := y₀
  obtain ⟨hx, -, hs₀⟩ := hy₀
  dsimp only at hx hs₀
  subst hx
  obtain ⟨s₁₀, hs₁₀⟩ := exists_reads m s₀
  have i1' := isoMaps_scale m hs₁ hs₁₀ ((GlobalTheory.Frames.ChgOf.secBC_id_iff _ _ _ _).1 hs₀) hσξ hσ₁
  have core : ∀ (e' : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Out.GtPt a.D₀ (epsR K))
      (v' : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → (epsR (PowerSeries K) ⟶ W.t.G))
      (u' : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → (epsR S ⟶ t.G)), (∀ τ k, LieImg W (e' τ k) (v' τ k)) →
      (∀ τ k, (u' τ k).left ≫ m2.φ = spMap (dualMap f) ≫ (v' τ k).left) → (∀ τ k, IsTangent (u' τ k)) →
      (∀ τ i, IsCombAt yF.x (fun k => (u' τ k).left ≫ m.φ) (X τ i) (yF.u τ i)) →
      IsArcFr W e' th f ⟨yF.x, xo, u₀, tan₀, eig₀, bas₀, s₀, gen₀⟩ := by
    intro e' v' u' h1 h2 h3 h4
    refine ⟨z, t, m, m2, φ.φ, hz, hzx, φ.cart.1.w, hm0.symm, hφ.symm.trans hn, fun τ k => ⟨v' τ k, (u' τ k).left,
      h1 τ k, ?_, h2 τ k, Over.w (u' τ k)⟩, θ, w, w2, σ', s₁₀, θ2, hθ, ⟨gw', rw'⟩, r2, i1', i2, ps, hs₁₀⟩
    exact congrFun (eq_of_isCombAt (hX τ) (fun k => (ExFr.tan_iff m _).2 (h3 τ k)) (tan₀ τ) (h4 τ) (hchg.2.1 τ)) k
  choose u hu using fun τ k => exists_baseChange m2.cart (v τ k)
  have hcomb : ∀ τ i, IsCombAt yF.x (fun k => (u τ k).left ≫ m.φ) (X τ i) (yF.u τ i) := fun τ i => by
    obtain ⟨vS, h1, h2⟩ := hvS τ i
    obtain rfl : vS = fun k => (u τ k).left ≫ m.φ := funext fun k => by
      obtain ⟨v'', b1, b2⟩ := h1 k
      have : v'' = (u τ k).left ≫ φ.φ := by
        rw [← cancel_mono Y.m.φ, b1, Category.assoc, ← hφ, hn, ← Category.assoc (u τ k).left, hu, Category.assoc]
      rw [b2, this, hm0, Category.assoc]
    exact h2
  refine ⟨ξ ^ (N - 1), N, _, hN, by rw [← pow_mul, mul_comm, pow_mul, hξ, one_pow], hchg, fun ht => core e v u hv hu
    (fun τ k => isTangent_baseChange m2.cart (hu τ k)
      (((GlobalTheory.T.exists_unique_constant_tangent_vectors_along_arc hL.globalFns E H Dw l Xo c _ _ Y K _ _ χ W (e τ k)).2 _ (hv τ k)).1 (ht τ k))) hcomb, ?_⟩
  choose e₀ he₀ using fun τ k => exists_gtComb (Pi.single k (1 : K)) (e τ)
  choose v₀ hv₀ using fun τ k => (GlobalTheory.T.exists_unique_constant_tangent_vectors_along_arc hL.globalFns E H Dw l Xo c _ _ Y K _ _ χ W (e₀ τ k)).1.exists
  choose u' hu' using fun τ k => exists_baseChange m2.cart (v₀ τ k)
  have hl : ∀ τ k, IsLieComb (Pi.single k (1 : S)) (u τ) (u' τ k) := fun τ k => by
    have h := isLieComb_baseChange m2.cart (hu τ) (hu' τ k)
      ((GlobalTheory.T.lieImg_iff_isLieComb_of_gtComb hL.globalFns E H Dw l Xo c _ _ Y K _ _ χ W _ _ _ _ (v τ) _ (hv τ) (he₀ τ k)).1 (hv₀ τ k))
    refine Eq.mp (congrArg (fun q => IsLieComb q (u τ) (u' τ k)) (funext fun j => ?_)) h
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [Pi.single_eq_of_ne hjk]
  have tp : ∀ τ i, (∀ k, IsTangent (u' τ k)) ∧
      IsCombAt yF.x (fun k => (u' τ k).left ≫ m.φ) (X τ i) (yF.u τ i) := fun τ i => by
    obtain ⟨U, hU⟩ := ExFr.exists_lift m (T := epsR S) (yF.u τ i) (yF.tan τ i).1
    have h1 := hcomb τ i
    have h2 := yF.tan τ i
    rw [← hU] at h1 h2 ⊢
    obtain ⟨b1, b2⟩ := tangent_parts (u τ) (u' τ) (hl τ) _ U ((ExFr.tan_iff m U).1 h2) ((ExFr.comb_iff m _ _ U).1 h1)
    exact ⟨b1, (ExFr.comb_iff m _ _ U).2 b2⟩
  exact ⟨e₀, he₀, core e₀ v₀ u' hv₀ hu' (fun τ k => (tp τ k).1 k) fun τ i => (tp τ i).2⟩
end GlobalTheory.ArcQ.NormalForm
