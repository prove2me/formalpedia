-- Prove2me | solution 1 for GlobalTheory.SphCyclic.exists_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:58:41.089563+00:00
-- url     : https://prove2.me/submissions/25a577d4-a8bd-4512-a6d3-cd8aa38c3230

import Mathlib
import Definitions.hex_69.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralIntegralGLMulRightComplexProductSigma
import Definitions.hex_bd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIntegralFacts
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_f5.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IrreducibleOfFixedLine
import Theorems.hex_0e.hex_c4.Thm_GlobalTheory_SphCyclic_irreducible_of_fixed_line
import Theorems.hex_f8.hex_4f.Thm_GlobalTheory_SphCyclic_transl_law
import Theorems.hex_8e.hex_cc.Thm_GlobalTheory_SphCyclic_transl_smooth
import Theorems.hex_f4.hex_97.Thm_GlobalTheory_SphCyclic_continuous_of_smooth
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_8e.hex_2e.Thm_GlobalTheory_SmGL_UnipHaar_continuous_conj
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
open MeasureTheory Topology
open scoped ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.SphCyclic
variable {G : Type} [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G]
namespace GlobalTheory.SphCyclic
theorem _root_.solution [MeasurableSpace G] [BorelSpace G] [T2Space G] (μ : Measure G) [μ.IsHaarMeasure]
    (K P : Subgroup G) (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) (hμ : μ K = 1)
    (hPK : ∀ g, ∃ p ∈ P, ∃ k ∈ K, g = p * k) (ψ : P → ℂ) (δ : P → ℂ) (hδ : ∀ p, conj (ψ p) * ψ p = δ p)
    (φ : G → ℂ) (hφP : ∀ (p : P) x, φ (p * x) = ψ p * φ x) (hφK : ∀ x, ∀ k ∈ K, φ (x * k) = φ x)
    (hφ1 : φ 1 = 1)
    (hinv : ∀ F : G → ℂ, Continuous F → (∀ (p : P) x, F (p * x) = δ p * F x) → ∀ g,
      ∫ x in (K : Set G), F (x * g) ∂μ = ∫ x in (K : Set G), F x ∂μ) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V) (ρ : G →* (V ≃ₗᵢ[ℂ] V)),
      (∀ x, IsOpen {g | ρ g x = x}) ∧
      (∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      ∃ v : V, ‖v‖ = 1 ∧ (∀ k ∈ K, ρ k v = v) ∧ ∀ g, inner ℂ v (ρ g v) = ∫ k in (K : Set G), φ (k * g) ∂μ := by
  have hc : ∀ f : transl φ, Continuous f.1 := fun f => continuous_of_smooth (transl_smooth hKo hφK f.2)
  have hc2 : ∀ f f' : transl φ, Continuous fun x => conj (f.1 x) * f'.1 x := fun f f' =>
    (Complex.continuous_conj.comp (hc f)).mul (hc f')
  have hi : ∀ f f' : transl φ, IntegrableOn (fun x => conj (f.1 x) * f'.1 x) K μ := fun f f' =>
    (hc2 f f').continuousOn.integrableOn_compact hKc
  have hsq : ∀ f : transl φ, ∫ x in (K : Set G), conj (f.1 x) * f.1 x ∂μ =
      ((∫ x in (K : Set G), ‖f.1 x‖ ^ 2 ∂μ : ℝ) : ℂ) := fun f => by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Complex.conj_mul']
    push_cast; rfl
  have hφk : ∀ k ∈ K, φ k = 1 := fun k hk => by rw [← one_mul k, hφK 1 k hk, hφ1]
  let core : InnerProductSpace.Core ℂ (transl φ) :=
    { inner := fun f f' => ∫ x in (K : Set G), conj (f.1 x) * f'.1 x ∂μ
      conj_inner_symm := fun f f' => by
        rw [← integral_conj]
        simp only [map_mul, Complex.conj_conj, mul_comm]
      re_inner_nonneg := fun f => by
        rw [hsq]
        exact integral_nonneg fun x => sq_nonneg _
      add_left := fun f f' f'' => by
        rw [← integral_add (hi f f'') (hi f' f'')]
        simp only [Submodule.coe_add, Pi.add_apply, map_add, add_mul]
      smul_left := fun f f' r => by
        rw [← integral_const_mul]
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
      definite := fun f hf => by
        rw [hsq, Complex.ofReal_eq_zero] at hf
        have hn : Continuous fun x => ‖f.1 x‖ ^ 2 := (hc f).norm.pow 2
        have h1 := (setIntegral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun x => sq_nonneg _)
          (hn.continuousOn.integrableOn_compact hKc)).1 hf
        have h2 := Measure.eqOn_open_of_ae_eq h1 hKo hn.continuousOn continuousOn_const
        refine Subtype.ext (funext fun g => ?_)
        obtain ⟨p, hp, k, hk, rfl⟩ := hPK g
        have h3 : f.1 k = 0 := by simpa using h2 hk
        rw [transl_law (hφP ⟨p, hp⟩) f.2, h3, mul_zero]
        rfl }
  letI : NormedAddCommGroup (transl φ) := InnerProductSpace.Core.toNormedAddCommGroup (cd := core)
  letI : InnerProductSpace ℂ (transl φ) := InnerProductSpace.ofCore core.toCore
  have hin : ∀ f f' : transl φ, inner ℂ f f' = ∫ x in (K : Set G), conj (f.1 x) * f'.1 x ∂μ := fun _ _ => rfl
  have hunit : ∀ g (f f' : transl φ), inner ℂ (translEquiv φ g f) (translEquiv φ g f') = inner ℂ f f' := by
    intro g f f'
    refine hinv (fun x => conj (f.1 x) * f'.1 x) (hc2 f f') (fun p x => ?_) g
    simp only [transl_law (hφP p) f.2, transl_law (hφP p) f'.2, map_mul, ← hδ]
    ring
  let ρ : G →* (transl φ ≃ₗᵢ[ℂ] transl φ) := MonoidHom.mk'
    (fun g => (translEquiv φ g).isometryOfInner (hunit g)) fun g h =>
      LinearIsometryEquiv.ext fun f => Subtype.ext (funext fun x => congrArg f.1 (mul_assoc x g h).symm)
  have hρ : ∀ g (f : transl φ) x, (ρ g f).1 x = f.1 (x * g) := fun _ _ _ => rfl
  let v : transl φ := ⟨φ, Submodule.subset_span ⟨1, by simp⟩⟩
  have hsm : ∀ x, IsOpen {g | ρ g x = x} := fun f => by
    let S : Subgroup G :=
      { carrier := {g | ρ g f = f}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => by
          show ρ (a * b) f = f
          rw [map_mul]
          exact (congrArg (ρ a) hb).trans ha
        inv_mem' := fun {a} ha => by
          show ρ a⁻¹ f = f
          rw [map_inv]
          exact (ρ a).symm_apply_eq.2 ha.symm }
    refine S.isOpen_of_mem_nhds (g := 1) ?_
    filter_upwards [transl_smooth hKo hφK f.2] with g hg
    exact Subtype.ext (funext hg)
  have hv : ∀ k ∈ K, ρ k v = v := fun k hk => Subtype.ext (funext fun x => hφK x k hk)
  have hcoef : ∀ g, inner ℂ v (ρ g v) = ∫ k in (K : Set G), φ (k * g) ∂μ := fun g => by
    rw [hin]
    refine setIntegral_congr_fun hKo.measurableSet fun k hk => ?_
    show conj (φ k) * φ (k * g) = _
    rw [hφk k hk, map_one, one_mul]
  refine ⟨transl φ, inferInstance, inferInstance, ρ, hsm, irreducible_of_fixed_line ρ K hKc hsm v hv ?_ ?_,
    v, ?_, hv, hcoef⟩
  · apply Submodule.map_injective_of_injective (transl φ).injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    rfl
  · intro f hf
    refine ⟨f.1 1, Subtype.ext (funext fun g => ?_)⟩
    obtain ⟨p, hp, k, hk, rfl⟩ := hPK g
    have h1 : f.1 k = f.1 1 := by rw [← one_mul k, ← hρ, hf k hk]
    show _ = f.1 1 * φ (p * k)
    rw [transl_law (hφP ⟨p, hp⟩) f.2, hφP ⟨p, hp⟩, h1, hφk k hk, mul_one, mul_comm]
  · have h1 := hcoef 1
    rw [map_one, setIntegral_congr_fun hKo.measurableSet (g := fun _ => (1 : ℂ))
      (fun k hk => by simpa using hφk k hk), setIntegral_const, Measure.real, hμ] at h1
    have h2 : inner ℂ v v = 1 := by simpa using h1
    rw [inner_self_eq_norm_sq_to_K] at h2
    have h3 : ‖v‖ ^ 2 = 1 := Complex.ofReal_eq_one.1 (by rw [Complex.ofReal_pow]; exact h2)
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3
end GlobalTheory.SphCyclic
