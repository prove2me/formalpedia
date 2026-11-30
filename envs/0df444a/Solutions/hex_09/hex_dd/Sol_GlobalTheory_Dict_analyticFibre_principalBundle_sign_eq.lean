-- Prove2me | solution 1 for GlobalTheory.Dict.analyticFibre_principalBundle_sign_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:28:51.803967+00:00
-- url     : https://prove2.me/submissions/5574d45b-f8f2-472f-8198-455dca3a317a

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_78.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_TripleProductTorusPeriodicBounded
import Definitions.hex_79.hex_90.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnalyticFibrePrincipalBundleSignEq
import Theorems.hex_0b.hex_56.Thm_GlobalTheory_Dict_FrameSign_exists_norm_add_le
import Theorems.hex_5f.hex_f3.Thm_GlobalTheory_Dict_FrameSign_exists_unit
import Theorems.hex_9b.hex_b0.Thm_GlobalTheory_Dict_FrameSign_comp_psum
import Theorems.hex_3d.hex_8b.Thm_GlobalTheory_Dict_FrameSign_pv_add
import Theorems.hex_72.hex_02.Thm_GlobalTheory_Dict_FrameSign_pv_zero
import Theorems.hex_43.hex_ce.Thm_GlobalTheory_Dict_FrameSign_ex_add_pv
import Theorems.hex_ae.hex_63.Thm_GlobalTheory_Dict_FrameSign_chi_add
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
import Theorems.hex_b1.hex_36.Thm_GlobalTheory_CubeValues_comp_psum
import Theorems.hex_b2.hex_0d.Thm_GlobalTheory_Dict_hx_eq_hermForm
import Theorems.hex_88.hex_cb.Thm_GlobalTheory_Dict_pv_smul
import Theorems.hex_c4.hex_15.Thm_GlobalTheory_Dict_span_image_pv
import Theorems.hex_2b.hex_c4.Thm_GlobalTheory_FrameUnits_form_eq_zero_and_const
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_27.hex_94.Thm_GlobalTheory_SW_TensLat_span_of_selfD
import Theorems.hex_a8.hex_0e.Thm_GlobalTheory_SelfCube_herm_add_left
import Theorems.hex_d9.hex_68.Thm_GlobalTheory_SelfCube_herm_add_right
import Theorems.hex_29.hex_4c.Thm_GlobalTheory_SelfCube_herm_conj
import Theorems.hex_b5.hex_88.Thm_GlobalTheory_SelfCube_herm_continuous
import Theorems.hex_e4.hex_20.Thm_GlobalTheory_SelfCube_herm_smul_left
import Theorems.hex_45.hex_85.Thm_GlobalTheory_SelfCube_herm_zero_left
import Theorems.hex_3c.hex_00.Thm_GlobalTheory_SelfCube_prod_finset_fin_two
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_97.hex_e6.Thm_GlobalTheory_ThFr_Hm_isHermitian
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_3f.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_add_left
import Theorems.hex_25.hex_51.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_conj
import Theorems.hex_d9.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_smul_left
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c1.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_ex_add
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory.Dict.FrameSign GlobalTheory.SelfCube
namespace GlobalTheory.Dict
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l) [Algebra c.F ℂ] (r g : ℕ) (X : Data E r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (e : Fin g ≃ Lt1 Dw) (x : Frame X.Ψ r) (L : Lt E r) (y : FrPt Xo c ℂ) (A : AnFib X bas idx e x L y), IsSympl X bas → x ∈ X.dom → SelfD X L → ∀ v ∈ L, A.χ v = eps1 X (H.w0 : E) v := by
  intro E _ _ _ H Dw l Xo c _ r g X bas idx e x L y A hs hx hL
  have hH := Hm_isHermitian idx hs hx
  set M := ThFr.Hm X bas idx x with hM
  have hχ0 : ∀ v ∈ L, A.χ v ≠ 0 := fun v hv h => by simpa [h] using A.χ_norm v hv
  have hz : A.χ 0 = 1 := by
    have := chi_add A hs hx L.zero_mem L.zero_mem
    have h0 : EF X 0 0 = 0 := by simp [EF_def, herm]
    simp only [add_zero, h0, Rat.cast_zero, mul_zero, Complex.exp_zero, _root_.mul_one] at this
    exact (mul_eq_left₀ (hχ0 0 L.zero_mem)).1 this.symm
  have hw : ∀ v ∈ L, (H.w0 : E) • v ∈ L := fun v hv => L.smul_mem H.w0 hv
  let F : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ) :=
    { toFun := fun z j => rowType X (idx j) (H.w0 : E) * z j
      map_add' := fun z w => funext fun j => mul_add _ _ _
      map_smul' := fun t z => funext fun j => mul_left_comm _ _ _ }
  have hF : ∀ v, pv X idx x ((H.w0 : E) • v) = F (pv X idx x v) := fun v => pv_smul idx x _ v
  let lam : ULift.{0} (Finset (Fin 2)) → (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ) :=
    fun J => ∑ k ∈ J.down, ![LinearMap.id, F] k
  have hex0 : A.ex 0 = 1 := (A.ex_ker 0).2 ⟨0, L.zero_mem, pv_zero.symm⟩
  obtain ⟨ψ, hψ, hψ0, hper⟩ := exists_unit Xo.univ.t.PP.isLB (fun z => (A.ex z).left) A.hol _ _
    (fun J => lam J) (fun J => (LinearMap.toContinuousLinearMap (lam J)).differentiable)
    (fun J z => by
      have := FrameSign.comp_psum A.ex hex0 A.ex_add (A.ex z) ![𝟙 _, Xo.univ.t.act.act H.w0]
        (fun k => ![LinearMap.id, F] k z) (fun k => by
          fin_cases k
          · exact Category.comp_id _
          · exact (A.ex_lin H.w0 z).symm) J.down
      simp only [lam, LinearMap.sum_apply]
      exact congrArg (·.left) this)
    A.fr A.fr_hol A.fr_ne A.fr_g Xo.univ.t.prim
  let pvh : (Fin r → E) →+ (Fin g → ℂ) := AddMonoidHom.mk' (pv X idx x) pv_add
  obtain ⟨R, hR⟩ := exists_norm_add_le (L.toAddSubgroup.map pvh)
    (span_image_pv idx hs hx L (TensLat.span_of_selfD X hL))
  have hFc : Continuous F := LinearMap.continuous_of_finiteDimensional F
  have key : ∀ v ∈ L, ∀ z, ψ (z + pv X idx x v) = eps1 X (H.w0 : E) v / A.χ v *
      cexp (Real.pi * (hermForm M z (F (pv X idx x v)) + hermForm M (F z) (pv X idx x v) -
          hermForm M z (pv X idx x v)) +
        Real.pi / 2 * (hermForm M (pv X idx x v) (F (pv X idx x v)) +
          hermForm M (F (pv X idx x v)) (pv X idx x v) - hermForm M (pv X idx x v) (pv X idx x v))) * ψ z := by
    intro v hv z
    let u : Finset (Fin 2) → Fin r → E := fun J => ∑ k ∈ J, ![v, (H.w0 : E) • v] k
    have huL : ∀ J, u J ∈ L := fun J => L.sum_mem fun k _ => by
      fin_cases k
      · exact hv
      · exact hw v hv
    have hup : ∀ J : ULift.{0} (Finset (Fin 2)), pv X idx x (u J.down) = lam J (pv X idx x v) := fun J => by
      simp only [lam, LinearMap.sum_apply]
      refine (map_sum pvh _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
      fin_cases k
      · rfl
      · exact hF v
    have h := hper z (z + pv X idx x v) _
      (fun J => A.χ (u J.down) * cexp (Real.pi * hermForm M (lam J z) (lam J (pv X idx x v)) +
        Real.pi / 2 * hermForm M (lam J (pv X idx x v)) (lam J (pv X idx x v))))
      (congrArg (·.left) (ex_add_pv A z hv)) (fun i hi => A.fr_per v hv i z hi)
      (fun J i hi => by
        have := A.fr_per _ (huL J.down) i _ hi
        rw [hx_eq_hermForm, hx_eq_hermForm, hup] at this
        rw [map_add]
        exact this)
    rw [prod_finset_fin_two (fun J : Finset (Fin 2) =>
      (A.χ (u J) * cexp (Real.pi * hermForm M (lam ⟨J⟩ z) (lam ⟨J⟩ (pv X idx x v)) +
        Real.pi / 2 * hermForm M (lam ⟨J⟩ (pv X idx x v)) (lam ⟨J⟩ (pv X idx x v)))) ^
          ((-1 : ℤ) ^ (2 - J.card)))] at h
    have a2 : A.χ (v + (H.w0 : E) • v) = A.χ v * A.χ ((H.w0 : E) • v) * eps1 X (H.w0 : E) v :=
      chi_add A hs hx hv (hw v hv)
    have c2 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
    have d2 : (0 : Fin 2) ≠ 1 := by decide
    simp only [u, lam, Finset.sum_pair d2, c2, hx_eq_hermForm, ← hM, Finset.sum_empty, Finset.sum_singleton,
      Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.add_apply, LinearMap.zero_apply,
      LinearMap.id_apply, Finset.card_empty, Finset.card_singleton, herm_zero_left, hz, a2,
      herm_add_left, SelfCube.herm_add_right, mul_zero, add_zero, Complex.exp_zero] at h
    have n1 := hχ0 v hv
    have n2 := hχ0 _ (hw v hv)
    generalize A.χ ((H.w0 : E) • v) = b at h n2
    norm_num at h
    refine mul_right_cancel₀ (mul_ne_zero n1 (Complex.exp_ne_zero _)) (h.trans ?_)
    simp only [mul_add, mul_sub, Complex.exp_add, Complex.exp_sub]
    field_simp
  obtain ⟨hD, hc⟩ := FrameUnits.form_eq_zero_and_const hR ψ hψ hψ0
    (fun z w => hermForm M z (F w) + hermForm M (F z) w - hermForm M z w)
    (((herm_continuous M continuous_id hFc).add (herm_continuous M hFc continuous_id)).sub
      (herm_continuous M continuous_id continuous_id))
    (fun z z' w => by simp only [map_add, herm_add_left]; ring)
    (fun t z w => by simp only [map_smul, herm_smul_left]; ring)
    (fun z w => by
      simp only [Complex.star_def, map_add, map_sub, ← herm_conj M hH]; ring)
    (by
      rintro _ ⟨v, hv, rfl⟩
      refine ⟨_, ?_, key v hv⟩
      rw [norm_div, A.χ_norm v hv, div_one, eps1, Complex.norm_exp]
      simp)
  intro v hv
  have h := key v hv 0
  have h1 := hD 0 (pv X idx x v)
  have h2 := hD (pv X idx x v) (pv X idx x v)
  rw [hc, h1, h2] at h
  simp only [mul_zero, add_zero, Complex.exp_zero, _root_.mul_one] at h
  exact ((div_eq_one_iff_eq (hχ0 v hv)).1 ((mul_eq_right₀ (hψ0 0)).1 h.symm)).symm
end GlobalTheory.Dict
