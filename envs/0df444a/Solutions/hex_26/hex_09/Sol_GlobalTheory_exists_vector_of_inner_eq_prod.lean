-- Prove2me | solution 1 for GlobalTheory.exists_vector_of_inner_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:58:12.623726+00:00
-- url     : https://prove2.me/submissions/48212334-2a10-4490-bf2a-56b269360873

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_b0.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEquivariantMultilinearOfMatrixCoeffEqUnita
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {H : ι → Type}
    [∀ τ, NormedAddCommGroup (H τ)] [∀ τ, InnerProductSpace ℂ (H τ)]
    {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : ι → Type} (e : ∀ τ, A τ → H τ) (f : (∀ τ, A τ) → K) (c : ℝ)
    (hd : ∀ τ, Dense (Submodule.span ℂ (Set.range (e τ)) : Set (H τ)))
    (hf : ∀ a b, ⟪f a, f b⟫_ℂ = (c : ℂ) * ∏ τ, ⟪e τ (a τ), e τ (b τ)⟫_ℂ) (y : ∀ τ, H τ) :
    ∃ z ∈ closure (Submodule.span ℂ (Set.range f) : Set K),
      (∀ a, ⟪f a, z⟫_ℂ = (c : ℂ) * ∏ τ, ⟪e τ (a τ), y τ⟫_ℂ) ∧
        ⟪z, z⟫_ℂ = (c : ℂ) * ∏ τ, ⟪y τ, y τ⟫_ℂ := by
  classical
  let B : (∀ τ, H τ) → (∀ τ, H τ) → ℂ := fun p q => (c : ℂ) * ∏ τ, ⟪p τ, q τ⟫_ℂ
  have hBc : Continuous fun p : (∀ τ, H τ) × (∀ τ, H τ) => B p.1 p.2 := by
    simp only [B]; fun_prop
  let lin : (∀ τ, A τ →₀ ℂ) → (∀ τ, H τ) := fun x τ => Finsupp.linearCombination ℂ (e τ) (x τ)
  let P : (∀ τ, A τ →₀ ℂ) → K := fun x =>
    ∑ a ∈ Fintype.piFinset (fun τ => (x τ).support), (∏ τ, x τ (a τ)) • f a
  have hPmem : ∀ x, P x ∈ Submodule.span ℂ (Set.range f) := fun x =>
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have h1 : ∀ x (z : K) (q : ∀ τ, H τ), (∀ a, ⟪f a, z⟫_ℂ = B (fun τ => e τ (a τ)) q) →
      ⟪P x, z⟫_ℂ = B (lin x) q := by
    intro x z q hz
    simp only [P, B, lin, sum_inner, inner_smul_left, hz, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [Finset.prod_univ_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_mul_distrib, map_prod]
    ring
  have hconj : ∀ p q, (starRingEnd ℂ) (B p q) = B q p := by
    intro p q
    simp only [B, map_mul, map_prod, inner_conj_symm, Complex.conj_ofReal]
  have h2 : ∀ x a, ⟪f a, P x⟫_ℂ = B (fun τ => e τ (a τ)) (lin x) := by
    intro x a
    rw [← inner_conj_symm, h1 x (f a) (fun τ => e τ (a τ)) (fun b => hf b a), hconj]
  have h3 : ∀ x x', ⟪P x, P x'⟫_ℂ = B (lin x) (lin x') := fun x x' => h1 x _ _ (h2 x')
  have hdl : DenseRange lin := by
    have : DenseRange (Pi.map fun τ => fun x : A τ →₀ ℂ => Finsupp.linearCombination ℂ (e τ) x) := by
      refine DenseRange.piMap fun τ => ?_
      have := hd τ
      rw [← Finsupp.range_linearCombination, LinearMap.coe_range] at this
      exact this
    exact this
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (hdl y)
  choose x hx using hu
  have hlim' : Filter.Tendsto (fun n => lin (x n)) Filter.atTop (nhds y) := by
    simpa only [hx] using hlim
  have hcau : CauchySeq fun n => P (x n) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    let G : (∀ τ, H τ) × (∀ τ, H τ) → ℝ := fun p =>
      Real.sqrt (B p.1 p.1 - B p.1 p.2 - B p.2 p.1 + B p.2 p.2).re
    have hG : Continuous G := by
      simp only [G, B]; fun_prop
    have hG0 : G (y, y) = 0 := by simp [G]
    have ht : Filter.Tendsto (fun n : ℕ × ℕ => (lin (x n.1), lin (x n.2))) Filter.atTop (nhds (y, y)) := by
      rw [← Filter.prod_atTop_atTop_eq]
      exact (hlim'.comp Filter.tendsto_fst).prodMk_nhds (hlim'.comp Filter.tendsto_snd)
    have := (hG.tendsto (y, y)).comp ht
    rw [hG0] at this
    refine this.congr fun n => ?_
    simp only [Function.comp, G]
    rw [dist_eq_norm, @norm_eq_sqrt_re_inner ℂ, inner_sub_sub_self, h3, h3, h3, h3]
    rfl
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcau
  have h4 : ∀ a, ⟪f a, z⟫_ℂ = B (fun τ => e τ (a τ)) y := by
    intro a
    have t1 : Filter.Tendsto (fun n => ⟪f a, P (x n)⟫_ℂ) Filter.atTop (nhds ⟪f a, z⟫_ℂ) :=
      Filter.Tendsto.inner tendsto_const_nhds hz
    have t2 := (hBc.tendsto (fun τ => e τ (a τ), y)).comp (tendsto_const_nhds.prodMk_nhds hlim')
    refine tendsto_nhds_unique t1 (t2.congr fun n => ?_)
    rw [h2]; rfl
  refine ⟨z, mem_closure_of_tendsto hz (Filter.Eventually.of_forall fun n => hPmem _), h4, ?_⟩
  have t1 : Filter.Tendsto (fun n => ⟪P (x n), z⟫_ℂ) Filter.atTop (nhds ⟪z, z⟫_ℂ) :=
    Filter.Tendsto.inner hz tendsto_const_nhds
  have t2 := (hBc.tendsto (y, y)).comp (hlim'.prodMk_nhds tendsto_const_nhds)
  refine tendsto_nhds_unique t1 (t2.congr fun n => ?_)
  rw [h1 _ _ _ h4]; rfl
end GlobalTheory
