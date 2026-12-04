-- Prove2me | solution 1 for GlobalTheory.Mem.AnisoQuotient.exists_bounded_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:50:14.975989+00:00
-- url     : https://prove2.me/submissions/25971a43-322e-4109-aa0d-e2e7aae53910

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_47.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteClassSetHermitianUnitaryOpenLevel
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundedUnitary
import Theorems.hex_6b.hex_59.Thm_GlobalTheory_Mem_AnisoQuotient_exists_short_notMem
import Theorems.hex_5e.hex_fe.Thm_GlobalTheory_Mem_AnisoQuotient_exists_norm_eq
import Theorems.hex_06.hex_57.Thm_GlobalTheory_Mem_AnisoQuotient_exists_basis
import Theorems.hex_89.hex_a1.Thm_GlobalTheory_Mem_AnisoQuotient_abs_det_eq_one
import Theorems.hex_ed.hex_bb.Thm_GlobalTheory_Mem_AnisoQuotient_norm_hform_le
import Theorems.hex_70.hex_93.Thm_GlobalTheory_Mem_AnisoQuotient_map_hform
import Theorems.hex_ba.hex_c0.Thm_GlobalTheory_Mem_AnisoQuotient_isIntegral_hform
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_0b.hex_12.Thm_Formalism_L2_Pj_FJ_exists_basis
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_43.hex_28.Thm_Formalism_UG_P_hform_mulVec
import Theorems.hex_55.hex_01.Thm_GlobalTheory_FockBasisMatrix_exists_basis
import Theorems.hex_29.hex_4c.Thm_GlobalTheory_HermClass_exists_int_mul_isIntegral
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_38.hex_87.Thm_GlobalTheory_Mem_ClassFinite_hform_mulVec
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_e4.hex_07.Thm_GlobalTheory_QuadNormBase_exists_basis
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
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.AnisoQuotient
variable {E I : Type} [Field E] [NumberField E] [Fintype I] {τ : I → (E →+* ℂ)}
variable {σ : E →+* E}
namespace GlobalTheory.Mem.AnisoQuotient
theorem _root_.solution [IsTotallyComplex E] (hτ : Function.Bijective fun i => InfinitePlace.mk (τ i))
    (hσ : ∀ i x, τ i (σ x) = star (τ i x)) {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (hJ : J.det ≠ 0)
    (han : ∀ x, x ≠ 0 → Formalism.UG.hform σ J x x ≠ 0) :
    ∃ R : ℝ, ∀ G : Matrix (Fin n) (Fin n) (I → ℂ),
      Formalism.UG.cT (starRingEnd (I → ℂ)) G * J.map (Pi.ringHom τ) * G = J.map (Pi.ringHom τ) →
      ∃ B : Matrix (Fin n) (Fin n) E, B.det ≠ 0 ∧ (∀ a b, IsIntegral ℤ (B a b)) ∧
        ∀ a b, ‖(G * B.map (Pi.ringHom τ)) a b‖ ≤ R := by
  classical
  obtain ⟨b, hb⟩ := exists_basis hτ
  obtain ⟨N, hN0, hN⟩ := HermClass.exists_int_mul_isIntegral E (Set.finite_range fun p : Fin n × Fin n => J p.1 p.2)
  let S : ℝ := ‖((N : ℤ) : I → ℂ)‖ * ∑ a, ∑ b, ‖J.map (Pi.ringHom τ) a b‖
  have hS : 0 ≤ S := by positivity
  obtain ⟨R, hR⟩ := exists_short_notMem (Pi.basis fun _ : Fin n => b) (c := (S + 1)⁻¹) (by positivity)
  have hL : ∀ v ∈ Submodule.span ℤ (Set.range (Pi.basis fun _ : Fin n => b)),
      ∃ x : Fin n → E, (∀ a, IsIntegral ℤ (x a)) ∧ v = fun a => Pi.ringHom τ (x a) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨⟨a, k⟩, rfl⟩ := hv
      refine ⟨Pi.single a (integralBasis E k), fun a' => ?_, funext fun a' => ?_⟩
      · rw [Pi.single_apply]
        split_ifs
        · rw [integralBasis_apply]; exact (RingOfIntegers.basis E k).2
        · exact isIntegral_zero
      · rw [Pi.basis_apply, hb, Pi.single_apply, Pi.single_apply, apply_ite (Pi.ringHom τ), map_zero]
    | zero => exact ⟨0, fun _ => isIntegral_zero, funext fun a => by simp⟩
    | add v w _ _ hv hw =>
      obtain ⟨x, hx, rfl⟩ := hv
      obtain ⟨y, hy, rfl⟩ := hw
      exact ⟨x + y, fun a => (hx a).add (hy a), funext fun a => by simp⟩
    | smul m v _ hv =>
      obtain ⟨x, hx, rfl⟩ := hv
      exact ⟨m • x, fun a => (hx a).zsmul m, funext fun a => by simp⟩
  refine ⟨R, fun G hG => ?_⟩
  have hJu : IsUnit (J.map (Pi.ringHom τ)).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hJ.isUnit.map _
  have hR' := hR _ (abs_det_eq_one hJu hG) (fun v hv hv0 => by
    obtain ⟨x, hx, rfl⟩ := hL v hv
    have hx0 : x ≠ 0 := fun h => hv0 (funext fun a => by simp [h])
    have hi := isIntegral_hform (σ := σ) (fun a b => hN _ ⟨(a, b), rfl⟩) hx hx
    obtain ⟨φ, hφ⟩ := NumberField.exists_conjugate_one_le_norm (K := E) (α := ⟨_, hi⟩) (fun h =>
      mul_ne_zero (Int.cast_ne_zero.2 hN0) (han x hx0) (congrArg (fun z : 𝓞 E => (z : E)) h))
    obtain ⟨i, hi'⟩ := exists_norm_eq hτ.2 φ
    rw [hi'] at hφ
    have h1 : 1 ≤ ‖Pi.ringHom τ ((N : E) * Formalism.UG.hform σ J x x)‖ :=
      hφ.trans (norm_le_pi_norm (Pi.ringHom τ ((N : E) * Formalism.UG.hform σ J x x)) i)
    rw [map_mul, map_intCast, map_hform hσ, ← hG, ← GlobalTheory.Mem.ClassFinite.hform_mulVec] at h1
    change _ ≤ ‖G *ᵥ fun a => Pi.ringHom τ (x a)‖
    generalize (G *ᵥ fun a => Pi.ringHom τ (x a)) = y at h1
    have h2 : 1 ≤ S * ‖y‖ ^ 2 := by
      refine h1.trans ((norm_mul_le _ _).trans ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_hform_le _ (norm_le_pi_norm y) (norm_le_pi_norm y) (norm_nonneg _))
        (norm_nonneg _)
    by_contra h3
    have h4 : ‖y‖ * (S + 1) < 1 := by
      rwa [not_le, ← one_div, lt_div_iff₀ (by positivity)] at h3
    have h5 := norm_nonneg y
    have h6 : 0 ≤ ‖y‖ * S := by positivity
    nlinarith)
  let Sx : Set (Fin n → E) := {x | (∀ a, IsIntegral ℤ (x a)) ∧ ‖G *ᵥ fun a => Pi.ringHom τ (x a)‖ ≤ R}
  have hsp : Submodule.span E Sx = ⊤ := by
    by_contra h
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    let g : (Fin n → I → ℂ) →ₗ[I → ℂ] (I → ℂ) :=
      ∑ a, Pi.ringHom τ (f (Pi.single a 1)) • LinearMap.proj a
    have hg : ∀ x : Fin n → E, g (fun a => Pi.ringHom τ (x a)) = Pi.ringHom τ (f x) := fun x => by
      rw [LinearMap.pi_apply_eq_sum_univ f x, map_sum]
      simp only [g, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, map_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_comm]
      congr 3
      funext j
      simp [Pi.single_apply, eq_comm]
    haveI : Nonempty I := hτ.2.nonempty
    obtain ⟨v, hv, hvW, hvR⟩ := hR' (LinearMap.ker (g.restrictScalars ℝ)) (fun h' => hf0 (LinearMap.ext fun x => by
      have : g.restrictScalars ℝ (fun a => Pi.ringHom τ (x a)) = 0 := LinearMap.mem_ker.1 (h' ▸ Submodule.mem_top)
      exact (Pi.ringHom τ).injective (by rw [← hg, LinearMap.zero_apply, map_zero]; exact this)))
    obtain ⟨x, hx, rfl⟩ := hL v hv
    refine hvW ?_
    have : f x = 0 := hf (Submodule.subset_span ⟨hx, hvR⟩)
    change g _ = 0
    rw [hg, this, map_zero]
  obtain ⟨v, hv, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq E Sx
  have hr : n = Module.finrank E (Submodule.span E Sx) := by rw [hsp, finrank_top]; simp
  refine ⟨(Matrix.of fun k => v (Fin.cast hr k))ᵀ, ?_, fun a k => (hv _).1 a, fun a k => ?_⟩
  · rw [det_transpose]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1
      (hli.comp _ (Fin.cast_injective hr)))).ne_zero
  · exact (norm_le_pi_norm (G *ᵥ fun a => Pi.ringHom τ (v (Fin.cast hr k) a)) a).trans (hv _).2
end GlobalTheory.Mem.AnisoQuotient
