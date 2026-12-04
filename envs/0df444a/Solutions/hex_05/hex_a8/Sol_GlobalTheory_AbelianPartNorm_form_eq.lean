-- Prove2me | solution 1 for GlobalTheory.AbelianPartNorm.form_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:38:13.424412+00:00
-- url     : https://prove2.me/submissions/6e2f7620-16cb-456e-a97e-d179b5d3946c

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_49.hex_05.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaL2OfAnalyticGenerator
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_19.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NormalFormsEqOfKeyDataIsoComplex
import Definitions.hex_db.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AppellHumbertUnifTangentWeilPairing
import Definitions.hex_b6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueLinearLiftOfHolomorphicAbelianVariet
import Definitions.hex_30.hex_73.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HermFormPullEqOfLbIsoPow
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_21.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AbelianPartSectionNormSqEqThetaData
import Theorems.hex_04.hex_cf.Thm_GlobalTheory_AbelianPartNorm_exists_lattice
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_ca.hex_2f.Thm_GlobalTheory_PullHermitian_hermForm_pull
import Theorems.hex_bb.hex_6f.Thm_GlobalTheory_PullHermitian_hermForm_sub_smul
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_3a.hex_3b.Thm_GlobalTheory_ThetaAH_exp_mul_thetaChar_automorphy
import Theorems.hex_8c.hex_29.Thm_GlobalTheory_ThetaHalf_thetaChar_holomorphic_ne_zero
import Theorems.hex_ba.hex_6a.Thm_GlobalTheory_ThetaSquareIntegrable_eq_zero_of_entire_mul
import Theorems.hex_0d.hex_4d.Thm_GlobalTheory_ThetaSquareIntegrable_posDef_form
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_14.hex_82.Thm_GlobalTheory_appellHumbert_trivial_of_nowhere_vanishing
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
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
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries Matrix Topology
open MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open GlobalTheory GlobalTheory.AbelianPartNorm
namespace GlobalTheory.AbelianPartNorm
theorem _root_.solution {n g : ℕ} {τ : Matrix (Fin n) (Fin n) ℂ} {c₁ c₂ : Fin n → ℂ} (hs : τ.IsSymm)
    (hp : (τ.map Complex.im).PosDef) (h₁ : ∀ i, c₁ i = 0 ∨ c₁ i = 1 / 2) (h₂ : ∀ i, c₂ i = 0 ∨ c₂ i = 1 / 2)
    {κ : ℂ} (hκ : κ ≠ 0) {Λ : Submodule ℤ (Fin g → ℂ)} {Hm : Matrix (Fin g) (Fin g) ℂ} (hH : Hm.IsHermitian)
    {χ : Λ → ℂ} (hχ : ∀ l, ‖χ l‖ = 1) {θ : (Fin g → ℂ) → ℂ}
    (hθ : ∀ (l : Λ) z, θ (z + l) = χ l * Complex.exp (Real.pi * hermForm Hm z l + Real.pi / 2 * hermForm Hm l l) * θ z)
    (F : (Fin n → ℂ) →ₗ[ℂ] (Fin g → ℂ))
    (hF : ∀ a b : Fin n → ℤ, F ((fun i => (a i : ℂ)) + τ *ᵥ (fun i => (b i : ℂ))) ∈ Λ)
    {ρ : (Fin n → ℂ) → ℂ} (hρ : Differentiable ℂ ρ) (hρn : ∀ x, ρ x ≠ 0) (hρ0 : ρ 0 = 1)
    (e : ∀ x, κ * thetaChar τ c₁ c₂ x = θ (F x) * ρ x) :
    (∀ x y, hermForm Hm (F x) (F y) = x ⬝ᵥ ((τ.map Complex.im)⁻¹).map (fun x : ℝ => (x : ℂ)) *ᵥ star y) ∧
      ∀ x, ‖θ (F x)‖ ^ 2 * Real.exp (-Real.pi * (hermForm Hm (F x) (F x)).re) =
        ‖κ‖ ^ 2 * (‖thetaChar τ c₁ c₂ x‖ ^ 2 * Real.exp (-2 * Real.pi * ((fun i => (x i).im) ⬝ᵥ
          (((τ.map Complex.im)⁻¹) *ᵥ fun i => (x i).im)))) := by
  obtain ⟨Λ₀, d₀, s₀, m₀⟩ := exists_lattice hp
  obtain ⟨H₀, hH₀⟩ : ∃ H₀, H₀ = (1 : Matrix (Fin n) (Fin n) ℂ)ᵀ * ((τ.map Complex.im)⁻¹).map (fun x : ℝ => (x : ℂ)) *
    (1 : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : (Fin n → ℂ) → ℂ, q = fun z => Real.pi / 2 * (((1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ z) ⬝ᵥ
    (((τ.map Complex.im)⁻¹).map (fun x : ℝ => (x : ℂ)) *ᵥ ((1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ z))) := ⟨_, rfl⟩
  have hq0 : q 0 = 0 := by simp [hq]
  have hqd : Differentiable ℂ q := by
    rw [hq]
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  obtain ⟨an1, an2⟩ := GlobalTheory.ThetaAH.exp_mul_thetaChar_automorphy n τ 1 H₀ c₁ c₂ q hs hp h₁ h₂ hH₀ (fun z => by rw [hq])
  simp only [Matrix.one_mulVec] at an1 an2
  obtain ⟨θd, θne⟩ := (GlobalTheory.ThetaHalf.thetaChar_holomorphic_ne_zero n c₁ c₂ h₁ h₂).1 _ hs hp
  have hH₀h : H₀.IsHermitian := hH₀ ▸ (GlobalTheory.ThetaSquareIntegrable.posDef_form hp (by simp)).1
  have hc : ∀ l : Λ₀, ∃ x : ℂ, ‖x‖ = 1 ∧ ∀ z, Complex.exp (q (z + l)) * thetaChar τ c₁ c₂ (z + l) =
      x * Complex.exp (Real.pi * hermForm H₀ z l + Real.pi / 2 * hermForm H₀ l l) *
        (Complex.exp (q z) * thetaChar τ c₁ c₂ z) := fun l => by
    obtain ⟨a, b, h⟩ := (m₀ l).1 l.2
    exact an2 l a b h
  choose χ₀ hχ₀ hl₀ using hc
  have hΛ : ∀ l : Λ₀, F l ∈ Λ := fun l => by
    obtain ⟨a, b, h⟩ := (m₀ l).1 l.2
    rw [h]; exact hF a b
  set H₂ := (LinearMap.toMatrix' F).transpose * Hm * (LinearMap.toMatrix' F).transpose.conjTranspose with hH₂
  have hH₂h : H₂.IsHermitian := Matrix.isHermitian_mul_mul_conjTranspose _ hH
  have hsub : ∀ z w, hermForm (H₀ - H₂) z w = hermForm H₀ z w - hermForm Hm (F z) (F w) := fun z w => by
    have := PullHermitian.hermForm_sub_smul H₀ H₂ 1 1 z w
    rwa [one_smul, one_smul, _root_.one_mul, _root_.one_mul, hH₂, PullHermitian.hermForm_pull] at this
  have hrd : Differentiable ℂ fun x => Complex.exp (q x) * ρ x := hqd.cexp.mul hρ
  have key := appellHumbert_trivial_of_nowhere_vanishing n Λ₀ s₀ (H₀ - H₂) (fun l => χ₀ l / χ ⟨F l, hΛ l⟩)
    (fun x => Complex.exp (q x) * ρ x) (hH₀h.sub hH₂h) (fun l => by simp [hχ, hχ₀]) hrd
    (fun x => mul_ne_zero (Complex.exp_ne_zero _) (hρn x)) (fun l z => by
      rw [← sub_eq_zero]
      refine GlobalTheory.ThetaSquareIntegrable.eq_zero_of_entire_mul (D := fun z : Fin n → ℂ => Complex.exp (q (z + l)) * ρ (z + l) -
        χ₀ l / χ ⟨F l, hΛ l⟩ * Complex.exp (Real.pi * hermForm (H₀ - H₂) z l + Real.pi / 2 * hermForm (H₀ - H₂) l l) *
          (Complex.exp (q z) * ρ z)) θd θne ?_ (Filter.Eventually.of_forall fun x => ?_)
      · have c3 := hrd.continuous
        have c4 : Continuous fun z => hermForm (H₀ - H₂) z l := by
          simp only [hermForm, dotProduct]; fun_prop
        exact ((c3.comp (continuous_add_const _)).sub ((continuous_const.mul
          ((continuous_const.mul c4).add continuous_const).cexp).mul c3)).continuousAt
      · have e1 := e x
        have e2 := e (x + l)
        have e3 := hθ ⟨F l, hΛ l⟩ (F x)
        have e4 := hl₀ l x
        rw [map_add, e3] at e2
        have h4 : χ ⟨F l, hΛ l⟩ ≠ 0 := norm_ne_zero_iff.1 (by rw [hχ]; exact one_ne_zero)
        simp only [hsub]
        have e5 : ∀ a b a' b' : ℂ, Complex.exp (Real.pi * (a - a') + Real.pi / 2 * (b - b')) =
            Complex.exp (Real.pi * a + Real.pi / 2 * b) / Complex.exp (Real.pi * a' + Real.pi / 2 * b') := by
          intro a b a' b'
          rw [← Complex.exp_sub]
          congr 1
          ring
        rw [e5]
        have h7 := Complex.exp_ne_zero (Real.pi * hermForm Hm (F x) (F l) + Real.pi / 2 * hermForm Hm (F l) (F l))
        simp only at e2
        generalize Complex.exp (Real.pi * hermForm Hm (F x) (F l) + Real.pi / 2 * hermForm Hm (F l) (F l)) = s' at *
        generalize Complex.exp (Real.pi * hermForm H₀ x l + Real.pi / 2 * hermForm H₀ l l) = s at *
        generalize χ ⟨F l, hΛ l⟩ = c at *
        apply mul_left_cancel₀ (mul_ne_zero hκ (mul_ne_zero h4 h7))
        have k1 := mul_inv_cancel₀ h4
        have k2 := mul_inv_cancel₀ h7
        rw [div_eq_mul_inv (χ₀ l), div_eq_mul_inv s]
        linear_combination (c * s' * Complex.exp (q (x + l)) * ρ (x + l)) * e1 -
          (ρ x * Complex.exp (q (x + l))) * e2 + κ * ρ x * e4 -
          κ * thetaChar τ c₁ c₂ x * χ₀ l * s * Complex.exp (q x) * ρ x * (s' * s'⁻¹ * k1 + k2))
  have hf : ∀ x y, hermForm Hm (F x) (F y) = hermForm H₀ x y := fun x y => by
    have h := hsub x y
    rw [key.1] at h
    have h0 : hermForm (0 : Matrix (Fin n) (Fin n) ℂ) x y = 0 := by simp [hermForm]
    rw [h0] at h
    exact (sub_eq_zero.1 h.symm).symm
  refine ⟨fun x y => by rw [hf, hH₀]; simp [hermForm], fun x => ?_⟩
  have h1 := key.2.2 x
  simp only [hq0, hρ0, Complex.exp_zero, _root_.mul_one] at h1
  have h2 : θ (F x) = κ * Complex.exp (q x) * thetaChar τ c₁ c₂ x := by
    linear_combination -(θ (F x)) * h1 - Complex.exp (q x) * e x
  rw [hf, ← an1 x, h2, norm_mul, norm_mul]
  ring
end GlobalTheory.AbelianPartNorm
