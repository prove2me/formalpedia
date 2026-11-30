-- Prove2me | solution 1 for CompanionTheory.D.gk.HC.form_propD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:45:41.361878+00:00
-- url     : https://prove2.me/submissions/5897cf9f-a453-4817-afc7-66f3464ff226

import Definitions.hex_4b.hex_ce.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_Clause1
import Definitions.hex_4f.hex_fe.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Upqcpt
import Definitions.hex_1e.hex_4e.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_LogNormEstimates
import Theorems.hex_ab.hex_19.Thm_CompanionTheory_D_gk_HC_adjZ_adjZD
import Theorems.hex_58.hex_e0.Thm_CompanionTheory_D_gk_HC_adjZ_singleD
import Theorems.hex_71.hex_d8.Thm_CompanionTheory_D_gk_HC_sameBlock_symmD
import Theorems.hex_a2.hex_6d.Thm_CompanionTheory_D_gk_HC_sameBlock_reflD
import Theorems.hex_eb.hex_40.Thm_CompanionTheory_D_gk_HC_sameBlock_of_posCD
import Theorems.hex_b0.hex_9c.Thm_CompanionTheory_D_gk_HC_isKC_EabD
import Theorems.hex_3a.hex_07.Thm_CompanionTheory_D_gk_HC_adj_ruleD
import Theorems.hex_a1.hex_63.Thm_CompanionTheory_D_gk_HC_mem_wtSubD
import Theorems.hex_ff.hex_98.Thm_CompanionTheory_D_gk_HC_raiseD
import Theorems.hex_67.hex_31.Thm_CompanionTheory_D_gk_HC_shD_shD
import Theorems.hex_95.hex_22.Thm_CompanionTheory_D_gk_HC_exists_hwD
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open Matrix
open scoped InnerProductSpace ComplexConjugate
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open Formalism.BasicNotions.TH
variable {p q : ℕ} {M : GKMod p q} {H₁ H₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
namespace CompanionTheory.D.gk.HC
theorem _root_.solution (ι₁ : M.V →ₗ[ℂ] H₁) (ι₂ : M.V →ₗ[ℂ] H₂) (h₁ : Function.Injective ι₁)
    (h₂ : Function.Injective ι₂) (s₁ : SkewD M ι₁) (s₂ : SkewD M ι₂) (hI : Formalism.MainNotions.SchurIrreducible.IrrGK M)
    (hA : Formalism.MainNotions.SchurIrreducible.AdmGK M) : ∃ c : ℝ, 0 < c ∧ ∀ v w, ⟪ι₂ v, ι₂ w⟫_ℂ = (c : ℂ) * ⟪ι₁ v, ι₁ w⟫_ℂ := by
  classical
  obtain ⟨μ, v, hvY, hv0⟩ := exists_hwD hI.1

  set Y := hwSub M.act μ
  haveI : FiniteDimensional ℂ Y := hA μ
  set Y₁ : Submodule ℂ H₁ := Y.map ι₁
  let e₁ : Y ≃ₗ[ℂ] Y₁ := Submodule.equivMapOfInjective ι₁ h₁ Y
  have he₁ : ∀ y : Y, ((e₁ y : Y₁) : H₁) = ι₁ y := fun y => rfl
  haveI : FiniteDimensional ℂ Y₁ := LinearEquiv.finiteDimensional e₁
  haveI : Nontrivial Y₁ := ⟨⟨e₁ ⟨v, hvY⟩, 0, fun h => hv0 (by
    have := congrArg Subtype.val (e₁.injective (h.trans e₁.map_zero.symm)); exact this)⟩⟩
  let β : Y₁ → Y₁ → ℂ := fun x x' => ⟪ι₂ (e₁.symm x), ι₂ (e₁.symm x')⟫_ℂ
  let f : Y₁ → (Y₁ →L[ℂ] ℂ) := fun x => LinearMap.toContinuousLinearMap
    { toFun := fun x' => β x x'
      map_add' := fun a b => by simp [β, inner_add_right]
      map_smul' := fun c a => by simp [β, inner_smul_right] }
  let T : Y₁ →ₗ[ℂ] Y₁ :=
    { toFun := fun x => (InnerProductSpace.toDual ℂ Y₁).symm (f x)
      map_add' := fun a b => ext_inner_right ℂ fun z => by
        simp only [InnerProductSpace.toDual_symm_apply, inner_add_left, f, β, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk, map_add, Submodule.coe_add]
      map_smul' := fun c a => ext_inner_right ℂ fun z => by
        simp only [InnerProductSpace.toDual_symm_apply, inner_smul_left, f, β, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk, map_smul, RingHom.id_apply, Submodule.coe_smul, inner_smul_left] }
  have hT : ∀ x x', ⟪T x, x'⟫_ℂ = β x x' := fun x x' => InnerProductSpace.toDual_symm_apply
  have hTs : T.IsSymmetric := fun x x' => by
    rw [hT, ← inner_conj_symm, hT]
    simp only [β, inner_conj_symm]
  obtain ⟨x₀, hx₀⟩ := (hTs.hasEigenvalue_iSup_of_finiteDimensional).exists_hasEigenvector
  set lam : ℝ := ⨆ x : { x : Y₁ // x ≠ 0 }, RCLike.re ⟪T x, x⟫_ℂ / ‖(x : Y₁)‖ ^ 2
  have hTx : T x₀ = (lam : ℂ) • x₀ := Module.End.mem_eigenspace_iff.1 hx₀.1
  set v₀ : Y := e₁.symm x₀
  have hv₀0 : (v₀ : M.V) ≠ 0 := fun h => hx₀.2 (by
    have : v₀ = 0 := Subtype.ext h
    simpa [v₀] using congrArg e₁ this)
  have hx₀v : (x₀ : H₁) = ι₁ (v₀ : M.V) := by rw [← he₁]; simp [v₀]
  have key2 : ∀ y ∈ Y, ⟪ι₂ (v₀ : M.V), ι₂ y⟫_ℂ = (lam : ℂ) * ⟪ι₁ (v₀ : M.V), ι₁ y⟫_ℂ := fun y hy => by
    have h := hT x₀ (e₁ ⟨y, hy⟩)
    rw [hTx, inner_smul_left, Complex.conj_ofReal] at h
    simp only [β, LinearEquiv.symm_apply_apply] at h
    rw [← h, Submodule.coe_inner, he₁, hx₀v]
  have hpos : 0 < lam := by
    have h := key2 v₀ v₀.2
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    have n1 : 0 < ‖ι₂ (v₀ : M.V)‖ := norm_pos_iff.2 fun h' => hv₀0 (h₂ (h'.trans (map_zero ι₂).symm))
    have n2 : 0 < ‖ι₁ (v₀ : M.V)‖ := norm_pos_iff.2 fun h' => hv₀0 (h₁ (h'.trans (map_zero ι₁).symm))
    have h' : ‖ι₂ (v₀ : M.V)‖ ^ 2 = lam * ‖ι₁ (v₀ : M.V)‖ ^ 2 := by
      apply Complex.ofReal_injective; push_cast; exact h
    nlinarith [pow_pos n1 2, pow_pos n2 2]

  have hv₀hw : ∀ a b, posC a b → M.act (Eab a b) (v₀ : M.V) = 0 := fun a b hab => by
    have := v₀.2
    simp only [Y, hwSub, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker] at this
    exact this.2 a b hab
  have hv₀wt : (v₀ : M.V) ∈ wtSub M.act μ := (Submodule.mem_inf.1 v₀.2).1
  let F : M.V →ₗ[ℂ] ℂ :=
    { toFun := fun w => ⟪ι₂ (v₀ : M.V), ι₂ w⟫_ℂ - (lam : ℂ) * ⟪ι₁ (v₀ : M.V), ι₁ w⟫_ℂ
      map_add' := fun a b => by simp only [map_add, inner_add_right]; ring
      map_smul' := fun c a => by simp only [map_smul, inner_smul_right, smul_eq_mul, RingHom.id_apply]; ring }
  have hFZ : ∀ Z w, F (M.act Z w) = ⟪ι₂ (M.act (adjZ Z) (v₀ : M.V)), ι₂ w⟫_ℂ -
      (lam : ℂ) * ⟪ι₁ (M.act (adjZ Z) (v₀ : M.V)), ι₁ w⟫_ℂ := fun Z w => by
    simp only [F, LinearMap.coe_mk, AddHom.coe_mk]
    rw [adj_ruleD s₂, adj_ruleD s₁, adjZ_adjZD]
  have hR : ∀ a b, posC a b → ∀ u, F (M.act (Eab b a) u) = 0 := fun a b hab u => by
    rw [hFZ, adjZ_singleD b a (sameBlock_symmD (sameBlock_of_posCD hab)), hv₀hw a b hab]
    simp
  have hne : ∀ ν, ν ≠ μ → ∀ w ∈ wtSub M.act ν, F w = 0 := by
    intro ν hν w hw
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hν
    have e1 := hFZ (Eab a a) w
    have hc : conj (((μ a : ℚ) : ℂ)) = ((μ a : ℚ) : ℂ) := by
      rw [show ((μ a : ℚ) : ℂ) = (((μ a : ℚ) : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
    rw [adjZ_singleD a a (sameBlock_reflD a), (mem_wtSubD.1 hv₀wt) a, (mem_wtSubD.1 hw) a] at e1
    simp only [map_smul, inner_smul_left, hc] at e1
    have e2 : ((ν a : ℚ) : ℂ) * F w = ((μ a : ℚ) : ℂ) * F w := by
      rw [← smul_eq_mul, e1]; simp only [F, LinearMap.coe_mk, AddHom.coe_mk]; ring
    have hne' : ((ν a : ℚ) : ℂ) - ((μ a : ℚ) : ℂ) ≠ 0 := sub_ne_zero.2 fun h => ha (Rat.cast_injective h)
    have e3 : (((ν a : ℚ) : ℂ) - ((μ a : ℚ) : ℂ)) * F w = 0 := by rw [sub_mul, e2, sub_self]
    exact (mul_eq_zero.1 e3).resolve_left hne'
  have heq : ∀ w ∈ wtSub M.act μ, F w = 0 := by
    intro w hw
    obtain ⟨W, hWf, hwW, hWs⟩ := M.kfin w
    let Rsp : Submodule ℂ M.V := Submodule.span ℂ {x | ∃ a b, posC a b ∧ ∃ u ∈ W, x = M.act (Eab b a) u}
    let Lw : Submodule ℂ M.V := W ⊓ wtSub M.act μ ⊓ Rsp
    haveI : FiniteDimensional ℂ Lw := Submodule.finiteDimensional_of_le (inf_le_left.trans inf_le_left)
    set L₁ : Submodule ℂ H₁ := Lw.map ι₁
    haveI : FiniteDimensional ℂ L₁ := Module.Finite.map _ _
    have hP : L₁.starProjection (ι₁ w) ∈ L₁ := (L₁.orthogonalProjectionOnto (ι₁ w)).2
    obtain ⟨l, hl, hlP⟩ := Submodule.mem_map.1 hP
    have hperp : ∀ x ∈ Lw, ⟪ι₁ (w - l), ι₁ x⟫_ℂ = 0 := fun x hx => by
      rw [map_sub, hlP]
      exact Submodule.starProjection_inner_eq_zero _ _ (Submodule.mem_map_of_mem hx)
    have hlL := (Submodule.mem_inf.1 (Submodule.mem_inf.1 hl).1)
    have hyW : w - l ∈ W := W.sub_mem hwW hlL.1
    have hywt : w - l ∈ wtSub M.act μ := Submodule.sub_mem _ hw hlL.2
    have hyhw : w - l ∈ hwSub M.act μ := by
      simp only [hwSub, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
      refine ⟨hywt, fun a b hab => ?_⟩
      set z := M.act (Eab a b) (w - l)
      have hzW : z ∈ W := hWs _ (isKC_EabD (sameBlock_of_posCD hab)) _ hyW
      have hbz : M.act (Eab b a) z ∈ Lw := by
        refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hWs _ (isKC_EabD (sameBlock_symmD (sameBlock_of_posCD hab))) _ hzW, ?_⟩,
          Submodule.subset_span ⟨a, b, hab, z, hzW, rfl⟩⟩
        have := raiseD (raiseD hywt a b) b a
        rwa [shD_shD] at this
      have h0 : ⟪ι₁ z, ι₁ z⟫_ℂ = 0 := by
        rw [adj_ruleD s₁, adjZ_singleD a b (sameBlock_of_posCD hab)]
        exact hperp _ hbz
      exact h₁ ((inner_self_eq_zero.1 h0).trans (map_zero ι₁).symm)
    have hFl : F l = 0 := by
      have hlR := (Submodule.mem_inf.1 hl).2
      refine Submodule.span_induction (p := fun x _ => F x = 0) ?_ (map_zero F) (fun x y _ _ hx hy => by
        rw [map_add, hx, hy, add_zero]) (fun c x _ hx => by rw [map_smul, hx, smul_zero]) hlR
      rintro x ⟨a, b, hab, u, -, rfl⟩
      exact hR a b hab u
    have hFy : F (w - l) = 0 := by
      simp only [F, LinearMap.coe_mk, AddHom.coe_mk]
      rw [key2 _ hyhw, sub_self]
    have : w = (w - l) + l := by abel
    rw [this, map_add, hFy, hFl, add_zero]
  have hall : ∀ w, F w = 0 := fun w => by
    refine Submodule.iSup_induction (fun ν => wtSub M.act ν) (motive := fun x => F x = 0) (M.wts w)
      (fun ν x hx => ?_) (map_zero F) (fun x y hx hy => by simp only [map_add, hx, hy, add_zero])
    by_cases h : ν = μ
    · subst h; exact heq x hx
    · exact hne ν h x hx

  let R : Submodule ℂ M.V :=
    { carrier := {x | ∀ w, ⟪ι₂ x, ι₂ w⟫_ℂ = (lam : ℂ) * ⟪ι₁ x, ι₁ w⟫_ℂ}
      add_mem' := fun {a b} ha hb w => by simp only [Set.mem_setOf_eq, map_add, inner_add_left, ha w, hb w]; ring
      zero_mem' := fun w => by simp
      smul_mem' := fun c a ha w => by simp only [Set.mem_setOf_eq, map_smul, inner_smul_left, ha w]; ring }
  have hRst : ∀ Z, ∀ y ∈ R, M.act Z y ∈ R := fun Z y hy w => by
    rw [adj_ruleD s₂, hy, adj_ruleD s₁]
  have hv₀R : (v₀ : M.V) ∈ R := fun w => by
    have := hall w
    simp only [F, LinearMap.coe_mk, AddHom.coe_mk] at this
    exact sub_eq_zero.1 this
  rcases hI.2 R hRst with h | h
  · exact absurd ((Submodule.eq_bot_iff R).1 h _ hv₀R) hv₀0
  · exact ⟨lam, hpos, fun v w => (h ▸ Submodule.mem_top : v ∈ R) w⟩
end CompanionTheory.D.gk.HC
