-- Prove2me | solution 1 for GlobalTheory.LocOrdUp.isLocOrd_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:00:02.894483+00:00
-- url     : https://prove2.me/submissions/b3f1cdde-3c97-47ff-a791-78f78edec71e

import Mathlib
import Definitions.hex_51.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecMulMapEqZero
import Definitions.hex_b2.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamificationIndexValuationCompatStatement
import Definitions.hex_31.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonarchimedeanNormBaseChange
import Theorems.hex_19.hex_11.Thm_GlobalTheory_LocOrdUp_exists_rightInverse
import Theorems.hex_9d.hex_01.Thm_GlobalTheory_LocOrdUp_existsUnique_of_rightInverse
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_0a.hex_4a.Thm_GlobalTheory_CM_EllComp_isVecOver_cancel
import Theorems.hex_1b.hex_cc.Thm_GlobalTheory_CM_EllComp_isVecOver_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_2e.hex_bf.Thm_GlobalTheory_FlatDegreeCompare_Indep_of_basis
import Theorems.hex_ab.hex_1f.Thm_GlobalTheory_FlatDegreeCompare_comb_comb
import Theorems.hex_83.hex_ff.Thm_GlobalTheory_FlatDegreeCompare_exists_frame
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_d1.hex_92.Thm_GlobalTheory_IsVecOver_isTangent
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_21.hex_93.Thm_GlobalTheory_LieComb_lieComb_algebra
import Theorems.hex_06.hex_86.Thm_GlobalTheory_PolPull_isCommMonObj_of_isGrpPullback
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_42.hex_00.Thm_GlobalTheory_SqZero_IsAway_cancel
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_68.hex_f8.Thm_GlobalTheory_T_ramification_index_valuation_compat
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_8e.hex_36.Thm_GlobalTheory_existsUnique_isVecOver
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_a1.hex_75.Thm_GlobalTheory_lieComb_baseChange
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_3f.hex_70.Thm_GlobalTheory_spMap_comp_spMap
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_17.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieBasis_baseChange
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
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
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.CM GlobalTheory.FlatDegreeCompare Matrix
open GlobalTheory GlobalTheory.LocOrdUp
namespace GlobalTheory.LocOrdUp
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] (i : k →+* k') (t : SAB H (Sp k)) (t' : SAB H (Sp k')) (n : SABMap t' t (spMap i)) (m : ℕ) (x : Fin m → (epsR k ⟶ t.G)) (x' : Fin m → (epsR k' ⟶ t'.G)) (𝔭 : HeightOneSpectrum (𝓞 k)) (𝔓 : HeightOneSpectrum (𝓞 k')) (ε : ℕ) (r : ℝ), Indep x → (∀ a, IsVecOver i n.φ (x a) (x' a)) → (∀ z : k, 𝔓.valuation k' (i z) = 𝔭.valuation k z ^ ε) → EigenvectorLieDegree.IsLocOrd t.G x 𝔭 r → EigenvectorLieDegree.IsLocOrd t'.G x' 𝔓 (ε * r) := by
  intro E _ _ _ H k k' _ _ _ _ i t t' n m x x' 𝔭 𝔓 ε r hx hxx hval hr
  obtain ⟨V, K, _, _, _, _, _, _, em, e₀, G, _, A, _, φ, ψ, v, u, u', M, ν, he₀, hv, hG, hφ, hψ, hxv, hu, hb, hM, hν,
    rfl⟩ := hr
  obtain ⟨W, L, _, _, _, _, _, _, f, g, em', e₂, d, hfg, hem, he₂, hd, hv', hvg⟩ :=
    GlobalTheory.T.ramification_index_valuation_compat k k' i 𝔭 𝔓 ε V K em e₀ hval he₀ hv
  have hf' : (algebraMap W L).comp f = g.comp (algebraMap V K) := RingHom.ext hfg
  obtain ⟨G₁, _, χ, h', hG₁⟩ : ∃ (G₁ : Over (Sp W)) (_ : GrpObj G₁) (χ : G₁.left ⟶ G.left),
      IsGrpPullback G₁ G (spMap f) χ ∧ IsSemiAbelian G₁ :=
    ⟨_, _, _, isGrpPullback_pullback G (spMap f), IsSemiAbelian.pullback _ G hG⟩
  obtain ⟨A₁, _, ω, hω⟩ : ∃ (A₁ : Over (Sp L)) (_ : GrpObj A₁) (ω : A₁.left ⟶ A.left),
      IsGrpPullback A₁ A (spMap g) ω := ⟨_, _, _, isGrpPullback_pullback A (spMap g)⟩
  have := hG.comm
  have := hG₁.comm
  have := hG.smooth
  have := hG₁.smooth
  have := PolPull.isCommMonObj_of_isGrpPullback hφ
  have := PolPull.isCommMonObj_of_isGrpPullback hω
  have n' : IsGrpPullback A₁ G (spMap (algebraMap W L) ≫ spMap f) (ω ≫ φ) :=
    (hω.comp hφ).congr (by rw [spMap_comp_spMap, spMap_comp_spMap, hf']) rfl
  have w : (ω ≫ φ) ≫ G.hom = (A₁.hom ≫ spMap (algebraMap W L)) ≫ spMap f :=
    n'.1.w.trans (Category.assoc _ _ _).symm
  have q := h'.1.lift_fst _ _ w
  have hφ₁ := h'.cancel (n'.congr rfl q.symm) (h'.1.lift_snd _ _ w)
  have n'' : IsGrpPullback A₁ t.G (spMap em' ≫ spMap i) (ω ≫ ψ) :=
    (hω.comp hψ).congr (by rw [spMap_comp_spMap, spMap_comp_spMap, hem]) rfl
  have w' : (ω ≫ ψ) ≫ t.G.hom = (A₁.hom ≫ spMap em') ≫ spMap i :=
    n''.1.w.trans (Category.assoc _ _ _).symm
  have q' := n.cart.1.lift_fst _ _ w'
  have hψ₁ := n.cart.cancel (n''.congr rfl q'.symm) (n.cart.1.lift_snd _ _ w')
  have tv : ∀ a, IsTangent (v a) := fun a => (hxv a).isTangent hψ (hx.1 a)
  obtain ⟨N, e, e', -, he, he', h, -⟩ := exists_frame hG hφ tv
  choose e₁ h₁ _ using fun j => existsUnique_isVecOver h'.1 (e j)
  have he₁ := Chart.isLieBasis_baseChange f h' he h₁
  choose e₁' h₂ _ using fun j => existsUnique_isVecOver hω.1 (e' j)
  have h₃ := fun j => EllComp.isVecOver_cancel h'.1 hφ₁.1 (h₁ j)
    (by rw [q, hf']; exact EllComp.isVecOver_comp (h j) (h₂ j))
  have he₁' := Chart.isLieBasis_baseChange _ hφ₁ he₁ h₃
  choose u₁ k₁ _ using fun j => existsUnique_isVecOver h'.1 (u j)
  choose u₁' k₂ _ using fun j => existsUnique_isVecOver hω.1 (u' j)
  have k₃ := fun j => EllComp.isVecOver_cancel h'.1 hφ₁.1 (k₁ j)
    (by rw [q, hf']; exact EllComp.isVecOver_comp (hu j).2.1 (k₂ j))
  choose v₁ l₂ _ using fun j => existsUnique_isVecOver hω.1 (v j)
  have l₃ := fun j => EllComp.isVecOver_cancel n.cart.1 hψ₁.1 (hxx j)
    (by rw [q', hem]; exact EllComp.isVecOver_comp (hxv j) (l₂ j))
  choose U₀ hU₀ _ using fun a => he.2 _ (hu a).1
  let U : Matrix (Fin m) (Fin N) V := U₀
  have hU : ∀ a, IsLieComb (U a) e (u a) := hU₀
  have hU' : ∀ a, IsLieComb (U.map (algebraMap V K) a) e' (u' a) := fun a =>
    (lieComb_baseChange _ _ _ G A φ hφ N e (u a) (U a) e' (u' a) h (hU a)).1 (hu a).2.1
  have hU₁ : ∀ a, IsLieComb (U.map f a) e₁ (u₁ a) := fun a =>
    (lieComb_baseChange _ _ _ G G₁ χ h' N e (u a) (U a) e₁ (u₁ a) h₁ (hU a)).1 (k₁ a)
  have hU₁' : ∀ a, IsLieComb ((U.map f).map (algebraMap W L) a) e₁' (u₁' a) := fun a =>
    (lieComb_baseChange _ _ _ G₁ A₁ _ hφ₁ N e₁ (u₁ a) (U.map f a) e₁' (u₁' a) h₃ (hU₁ a)).1 (k₃ a)
  choose C₀ hC₀ using fun a => (hu a).2.2
  let C : Matrix (Fin m) (Fin m) K := C₀
  have hC : ∀ a, IsLieComb (C a) v (u' a) := hC₀
  have hM₁ : ∀ a, IsLieComb (M.map g a) u₁' (v₁ a) := fun a =>
    (lieComb_baseChange _ _ g A A₁ ω hω m u' (v a) (M a) u₁' (v₁ a) k₂ (hM a)).1 (l₂ a)
  have tu₁ : ∀ a, IsTangent (u₁ a) := fun a => (k₁ a).isTangent h' (hu a).1
  have tu₁' : ∀ a, IsTangent (u₁' a) := fun a => (k₃ a).isTangent hφ₁ (tu₁ a)
  obtain ⟨R, hR⟩ := exists_rightInverse (K := K) U fun a c hc => by
    obtain ⟨a₁, a₂, -⟩ := LieComb.lieComb_algebra _ G N e he.1
    obtain ⟨y, hy⟩ := (a₁ a).exists
    obtain ⟨z, hz, -⟩ := existsUnique_isVecOver hφ.1 y
    have hz' := (lieComb_baseChange _ _ _ G A φ hφ N e y a e' z h hy).1 hz
    rw [← hc, ← comb_comb he'.1 hU', comb_comb tv hC] at hz'
    refine (existsUnique_congr fun b => ?_).1 (hb y z (a₂ _ _ hy) hz ⟨_, hz'⟩)
    rw [comb_comb he.1 hU]
    exact ⟨fun hb => (Indep.of_basis he).2 _ _ y hb hy, fun hb => hb ▸ hy⟩
  have hR₁ : U.map f * R.map f = 1 := by
    rw [← Matrix.map_mul, hR, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨W, L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, em', _,
    G₁, inferInstance, A₁, inferInstance, _, _, v₁, u₁, u₁', M.map g, d * ν, he₂, hv', hG₁, hφ₁, hψ₁, l₃,
    fun a => ⟨tu₁ a, k₃ a, _, (lieComb_baseChange _ _ g A A₁ ω hω m v (u' a) (C a) v₁ (u₁' a) l₂ (hC a)).1 (k₂ a)⟩,
    fun y z hy hz ⟨c, hc⟩ => ?_, hM₁, ?_, ?_⟩
  · obtain ⟨a, ha, -⟩ := he₁.2 y hy
    have hz' := (lieComb_baseChange _ _ _ G₁ A₁ _ hφ₁ N e₁ y a e₁' z h₃ ha).1 hz
    rw [comb_comb tu₁' hM₁, comb_comb he₁'.1 hU₁'] at hc
    refine (existsUnique_congr fun b => ?_).1 (existsUnique_of_rightInverse (algebraMap W L)
      (IsFractionRing.injective W L) hR₁ a _ ((Indep.of_basis he₁').2 _ _ z hc hz'))
    rw [comb_comb he₁.1 hU₁]
    exact ⟨fun hb => hb ▸ ha, fun hb => (Indep.of_basis he₁).2 _ _ y hb ha⟩
  · have : (M.map g).det = g M.det := (RingHom.map_det g M).symm
    rw [this, hvg, hν, ← WithZero.exp_nsmul]
    congr 1
    simp
  · have a₁ : (e₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 he₀.ne'
    have a₃ := congrArg (Nat.cast : ℕ → ℝ) hd
    have a₂ : (e₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 he₂.ne'
    push_cast at a₃ ⊢
    rw [← mul_div_assoc, div_eq_div_iff a₁ a₂]
    linear_combination (ν : ℝ) * a₃
end GlobalTheory.LocOrdUp
