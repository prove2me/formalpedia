-- Prove2me | solution 1 for GlobalTheory.CM.TenExp.exists_isExp_of_isTen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:33:34.99118+00:00
-- url     : https://prove2.me/submissions/8bc0e164-0f21-472a-9c35-cba71773a7dc

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_53.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsDiagonalCoordinates
import Definitions.hex_bf.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsIsHomFamilyComplex
import Definitions.hex_95.hex_98.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeilPairingEqOfIsomorphicCubePairings
import Definitions.hex_75.hex_22.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeilEqIffHermFormEqComplex
import Definitions.hex_9a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegersOfCmFieldConjStructure
import Definitions.hex_7d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveLieCharacterOfAdjoinGenerator
import Definitions.hex_9e.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearLiftOfIsMonHomPolAV
import Definitions.hex_ca.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsHermFormCurve
import Theorems.hex_46.hex_4e.Thm_GlobalTheory_CM_TenExp_countable_lattice
import Theorems.hex_2f.hex_f7.Thm_GlobalTheory_CM_TenExp_lift_unique
import Theorems.hex_ea.hex_5a.Thm_GlobalTheory_CM_TenExp_ex_smul_of_isLieComb
import Theorems.hex_75.hex_dc.Thm_GlobalTheory_CM_TenExp_exists_hermForm_curve
import Theorems.hex_0d.hex_e2.Thm_GlobalTheory_CM_TenExp_exists_isExp
import Theorems.hex_55.hex_38.Thm_GlobalTheory_CM_LieChar_ell_char
import Theorems.hex_cf.hex_4f.Thm_GlobalTheory_CM_OK_isDedekindDomain_and_projective
import Theorems.hex_77.hex_e9.Thm_GlobalTheory_CM_TenExp_card_type
import Theorems.hex_cd.hex_da.Thm_GlobalTheory_CM_TenExp_exists_diagonal_coordinates
import Theorems.hex_33.hex_0e.Thm_GlobalTheory_CM_TenExp_tensor_unif
import Theorems.hex_19.hex_58.Thm_GlobalTheory_CM_weilEq_iff_hermForm_eq
import Theorems.hex_36.hex_d1.Thm_GlobalTheory_CM_weilEq_of_lamEq
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_7c.hex_60.Thm_GlobalTheory_PureType_eq_const
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_2b.hex_2b.Thm_GlobalTheory_exists_linear_lift_of_isMonHom_polAV
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_2d.hex_67.Thm_P2M_GlobalTheory_Serre_IsTensor_tmul_smul__e066a276dd6b
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c1.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_ex_add
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.TenExp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
set_option maxHeartbeats 400000
namespace GlobalTheory.CM.TenExp
theorem _root_.solution : ThetaUnifAV → Out.Laws → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (ω : ℂ) (C : Ell H ℂ ω) (u₀ : HolUnif C.P.A C.P.L C.P.g) (c : ℂ) (D : Datum H) (ε : ℤˣ) (h : D.La → D.La → OK H) (T : PAT H (Sp ℂ)) (t : IsTen C D h T), c ≠ 0 → PureType.IsQuadLattice u₀.Λ H.d c → 0 < ((ε : ℤ) : ℝ) * ω.im → IsKForm D ε h → (D.q = 0 ∧ 2 * ω - 1 = H.rt0) ∨ (D.p = 0 ∧ 2 * ω - 1 = -H.rt0) →
  ∃ (g : ℕ) (ty : Fin g → (E →+* ℂ)) (Pe : D.La →+ (Fin g → ℂ)) (e : (Fin g → ℂ) → (Over.mk (spMap (RingHom.id ℂ)) ⟶ T.t.G)), IsTypeFn H D.p D.q ty ∧ IsExp T (RingHom.id ℂ) D ty Pe e ∧ (∀ a (z : ℂ), (e (z • Pe a)).left = (u₀.ex (fun _ => c * z) ≫ t.ten.tmul a).left) ∧
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (f : D.La →+ V), (∀ a, f (H.w0 • a) = ω • f a) → ∃ F : (Fin g → ℂ) →ₗ[ℂ] V, ∀ a, F (Pe a) = f a := by
  intro hT hL E _ _ _ H ω C u₀ c D ε h T t hc hΛ hε hh hsig
  obtain ⟨τ₀, hτ, hτv⟩ := LieChar.ell_char E H ℂ ω C
  have hact : ∀ o z, u₀.ex (τ₀ o • z) = u₀.ex z ≫ C.act.act o := fun o z =>
    ex_smul_of_isLieComb C.P u₀ C.basis _ (hf := C.act.hom o) (hτv o) z
  have hgen : ∀ o : OK H, ∃ m n : ℤ, o = m + n * wK H := fun o => by
    obtain ⟨m, hm, -⟩ := (OK_isDedekindDomain_and_projective E H).2.1 o
    exact ⟨_, _, hm⟩
  have hd : (0 : ℝ) < Real.sqrt H.d := Real.sqrt_pos.2 (by exact_mod_cast H.d_prime.pos)
  have hrt : H.rt0 ≠ 0 := fun h0 => by
    have := H.sqrt_neg_disc_sq
    rw [h0] at this
    exact H.d_prime.ne_zero (by simpa using this)
  have hω : ω = (1 + Complex.I * Real.sqrt H.d) / 2 ∨ ω = 1 - (1 + Complex.I * Real.sqrt H.d) / 2 := by
    have e : (2 * ω - 1) ^ 2 = (Complex.I * Real.sqrt H.d) ^ 2 := by
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
      rcases hsig with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h, H.sqrt_neg_disc_sq]
    exact (sq_eq_sq_iff_eq_or_eq_neg.1 e).imp (fun h => by linear_combination h / 2) fun h => by
      linear_combination h / 2
  have hεω : ((ε : ℤ) : ℝ) * ω.im = Real.sqrt H.d / 2 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases hω with rfl | rfl <;> simp at hε ⊢ <;> linarith
  have hsemi : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (f : D.La →+ V), (∀ a, f (H.w0 • a) = ω • f a) →
      ∀ (o : OK H) a, f (o • a) = τ₀ o • f a := fun V _ _ f hf o a => by
    obtain ⟨m, n, rfl⟩ := hgen o
    rw [add_smul, mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_add, map_zsmul, map_zsmul,
      show wK H • a = H.w0 • a from rfl, hf]
    simp [hτ, add_smul, mul_smul, Int.cast_smul_eq_zsmul]
  obtain ⟨rig, hrig⟩ := T.pol.rigid
  obtain ⟨u, Hm, χ, Ef, hAH, -, -, -, -, -, hE, -, hW⟩ := hT T.pol rig hrig
  choose F hF using fun a => exists_linear_lift_of_isMonHom_polAV C.P T.pol _ _ u₀ u (t.ten.tmul a) inferInstance
  choose R hR using fun s => exists_linear_lift_of_isMonHom_polAV T.pol T.pol _ _ u u (T.t.act.act s) (T.t.act.hom s)
  let P : D.La →+ (Fin T.g → ℂ) := AddMonoidHom.mk' (fun a => F a fun _ => c) fun a b => by
    have : F (a + b) = F a + F b := lift_unique u fun z => by
      rw [LinearMap.add_apply, u.ex_add, hF, hF, hF, t.ten.tmul_add, MonObj.comp_mul]
    rw [this, LinearMap.add_apply]
  have hFz : ∀ a (z : ℂ), F a (fun _ => c * z) = z • P a := fun a z => by
    refine Eq.trans (congrArg (F a) ?_) (map_smul (F a) z _)
    funext _
    simp [mul_comm]
  have hPz : ∀ (z : ℂ) a, u.ex (z • P a) = u₀.ex (fun _ => c * z) ≫ t.ten.tmul a := fun z a => by rw [← hFz, hF]
  have hRP : ∀ s a, R s (P a) = P (s • a) := fun s a => by
    have : R s ∘ₗ F a = F (s • a) := lift_unique u fun z => by
      rw [LinearMap.comp_apply, hR, hF, hF, t.lin, Category.assoc]
    exact DFunLike.congr_fun this _
  have hP : ∀ (o : OK H) a, P (o • a) = τ₀ o • P a := fun o a => by
    have : F (o • a) = τ₀ o • F a := lift_unique u fun z => by
      rw [LinearMap.smul_apply, ← map_smul, hF, hF, hact, t.ten.tmul_smul', Category.assoc]
    exact DFunLike.congr_fun this _
  have hform : ∀ a b, (hermForm Hm (P a) (P b)).im = D.EF a b := fun a b => by
    obtain ⟨u₁, H₁, χ₁, G, hAH₁, hG, hH₁⟩ := exists_hermForm_curve hT C.P C.dim u₀ H.d_prime.pos hc hΛ
    have := (weilEq_iff_hermForm_eq hT hL C.P C.P T.pol C.P u₀ u₀ u u₁ Hm H₁ χ χ₁ hAH hAH₁ _ _ _ _ (F a) (F b)
      (τ₀ (h a b) • G) G (hF a) (hF b) (fun z => by rw [LinearMap.smul_apply, ← map_smul, hG, hact])
      (fun z => by rw [hG, Category.comp_id])).1
      (weilEq_of_lamEq hL ℂ C.P C.P T.pol C.P _ _ _ _ inferInstance inferInstance (C.act.hom _) inferInstance
        (t.lam a b)) (fun _ => c * 1) (fun _ => c * 1)
    have e : τ₀ (h a b) • (fun _ => c * 1 : Fin C.P.g → ℂ) = fun _ => c * τ₀ (h a b) := by
      funext _
      simp [mul_comm]
    rw [hFz, hFz, one_smul, one_smul, LinearMap.smul_apply, ← map_smul, e, hH₁] at this
    have e' : h a b = (((ε : ℤ) * (D.EF (H.w0 • a) b - D.EF a b) : ℤ) : OK H) +
        (((ε : ℤ) * D.EF a b : ℤ) : OK H) * wK H := Subtype.ext (hh a b)
    rw [this, e', map_add, map_mul, map_intCast, map_intCast, hτ, map_one, _root_.mul_one, Complex.div_ofReal_im]
    simp only [Complex.mul_im, Complex.add_im, Complex.intCast_im, Complex.intCast_re, Complex.re_ofNat,
      Complex.im_ofNat]
    push_cast
    field_simp
    linear_combination (2 * (D.EF a b : ℝ)) * hεω
  have hi : Function.Injective P := (injective_iff_map_eq_zero _).2 fun a ha => D.unimod.1 (by
    ext b
    have := hform a b
    rw [ha] at this
    simp only [hermForm, zero_dotProduct, Complex.zero_im] at this
    rw [map_zero, LinearMap.zero_apply]
    exact_mod_cast this.symm)
  let _ : Algebra (OK H) ℂ := τ₀.toAlgebra
  let e₀ : ℂ →ₗ[OK H] Serre.Pts C.act (𝟙_ _) :=
    { toFun := fun z => Serre.Pts.mk _ (u₀.ex fun _ => c * z)
      map_add' := fun z w => Serre.Pts.ext (Eq.trans (congrArg u₀.ex (funext fun _ => mul_add _ _ _)) (u₀.ex_add _ _))
      map_smul' := fun o z => Serre.Pts.ext (Eq.trans (congrArg u₀.ex (funext fun _ => mul_left_comm _ _ _))
        (hact o _)) }
  let ex : (Fin T.g → ℂ) →+ Serre.Pts (Serre.comapAct T.t.act (algebraMap (OK H) (𝓞 E))) (𝟙_ _) :=
    AddMonoidHom.mk' (fun z => Serre.Pts.mk _ (u.ex z)) fun z w => Serre.Pts.ext (u.ex_add z w)
  have hex : ∀ v, ex v = 0 ↔ v ∈ u.Λ := u.ker
  let i₀ : Fin C.P.g := ⟨0, by rw [C.dim]; exact one_pos⟩
  obtain ⟨hsp, hker, huniv⟩ := tensor_unif (t.ten.equiv (𝟙_ _)) e₀
    (fun x => by
      obtain ⟨z, hz⟩ := u₀.ex_onto x.hom
      refine ⟨c⁻¹ * z i₀, Serre.Pts.ext (Eq.trans (congrArg u₀.ex ?_) hz)⟩
      rw [mul_inv_cancel_left₀ hc]
      exact (PureType.eq_const C.dim z i₀).symm)
    (fun z => by
      refine (u₀.ker _).trans ((hΛ _).trans ⟨?_, ?_⟩)
      · rintro ⟨m, n, e⟩
        have e := mul_left_cancel₀ hc (congrFun e i₀)
        rcases hω with hω | hω
        · exact ⟨m + n * wK H, show τ₀ _ = z by simp [e, hτ, hω]⟩
        · exact ⟨m + n * (1 - wK H), show τ₀ _ = z by simp [e, hτ, hω]⟩
      · rintro ⟨o, rfl⟩
        obtain ⟨m, n, rfl⟩ := hgen o
        have e : algebraMap (OK H) ℂ (m + n * wK H) = m + n * ω := show τ₀ _ = _ by simp [hτ]
        rw [e]
        rcases hω with hω | hω
        · exact ⟨m, n, funext fun _ => by linear_combination c * n * hω⟩
        · exact ⟨m + n, -n, funext fun _ => by push_cast; linear_combination c * n * hω⟩)
    ex (by simp only [hex]; exact countable_lattice u) P hP hi
    (fun z a => Serre.Pts.ext ((hPz z a).trans (t.ten.hom_equiv_tmul a (e₀ z)).symm))
  have ext : ∀ f f' : Module.End ℂ (Fin T.g → ℂ), (∀ a, f (P a) = f' (P a)) → f = f' := fun f f' e =>
    LinearMap.ext_on_range hsp e
  let r : 𝓞 E →+* Module.End ℂ (Fin T.g → ℂ) := RingHom.mk'
    { toFun := R
      map_one' := ext _ _ fun a => by rw [hRP, one_smul]; rfl
      map_mul' := fun s s' => ext _ _ fun a => by rw [Module.End.mul_apply, hRP, hRP, hRP, mul_smul] }
    fun s s' => ext _ _ fun a => (hRP _ _).trans (by
      rw [add_smul, map_add, ← hRP, ← hRP]; rfl)
  obtain ⟨g, B, ty, hB⟩ := exists_diagonal_coordinates r
  have hΛP : ∀ v, v ∈ u.Λ ↔ v ∈ P.range := fun v => (hex v).symm.trans (hker v)
  obtain ⟨e, he, heB⟩ := exists_isExp T D u hAH.1 hAH.2.1 P hi hΛP hform (fun k a b c hk hc => by
    have hEf : Ef ⟨P a, (hΛP _).2 ⟨a, rfl⟩⟩ ⟨P b, (hΛP _).2 ⟨b, rfl⟩⟩ = D.EF a b :=
      Int.cast_injective (α := ℝ)
        ((hE ⟨P a, (hΛP _).2 ⟨a, rfl⟩⟩ ⟨P b, (hΛP _).2 ⟨b, rfl⟩⟩).trans (hform a b))
    exact hW k ⟨P a, (hΛP _).2 ⟨a, rfl⟩⟩ ⟨P b, (hΛP _).2 ⟨b, rfl⟩⟩ c hk (by rw [hEf]; exact hc)) R hR hRP B ty hB
  have hu : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (f : D.La →+ V), (∀ a, f (H.w0 • a) = ω • f a) →
      ∃ F : (Fin g → ℂ) →ₗ[ℂ] V, ∀ a, F ((B.toAddEquiv.toAddMonoidHom.comp P) a) = f a := fun V _ _ f hf => by
    obtain ⟨F, hF⟩ := huniv V f (hsemi V f hf)
    exact ⟨F ∘ₗ B.symm.toLinearMap, fun a => by simp [hF]⟩
  refine ⟨g, ty, _, e, fun τ => ?_, he, fun a z => ?_, hu⟩
  · have := D.fin
    have hcard := card_type (ty := ty) (P := B.toAddEquiv.toAddMonoidHom.comp P) he.1.1
      (by
        have : Set.range (B.toAddEquiv.toAddMonoidHom.comp P) = B.toLinearMap '' Set.range P := Set.range_comp B P
        rw [this, ← Submodule.map_span, hsp, Submodule.map_top, LinearEquiv.range])
      (w := H.w0) (ω := ω) (fun a => by
        have : P (H.w0 • a) = ω • P a := hτ ▸ hP (wK H) a
        simp [this]) (hu ℂ) τ
    rw [D.rank] at hcard
    have h2 : 2 * τ H.w0 = 1 + τ H.rt := by
      simpa [map_ofNat] using congrArg (fun x : 𝓞 E => τ x) H.two_weight_eq_one_add_root
    have h3 : τ H.rt ^ 2 = H.rt0 ^ 2 := by
      rw [H.sqrt_neg_disc_sq]
      simpa using congrArg (fun x : 𝓞 E => τ x) H.rt_sq
    rcases hsig with ⟨h0, hs⟩ | ⟨h0, hs⟩
    · rw [h0] at hcard ⊢
      exact ⟨fun e => hcard.1 (by linear_combination (h2 + e - hs) / 2),
        fun e => hcard.2 fun e' => e (by linear_combination 2 * e' + hs - h2)⟩
    · rw [h0, zero_add] at hcard
      rw [h0]
      exact ⟨fun e => hcard.2 fun e' => hrt (by linear_combination (2 * e' + hs - h2 - e) / 2),
        fun e => hcard.1 (by linear_combination (h2 + (sq_eq_sq_iff_eq_or_eq_neg.1 h3).resolve_left e - hs) / 2)⟩
  · rw [← hPz, ← heB, map_smul]
    rfl
end GlobalTheory.CM.TenExp
