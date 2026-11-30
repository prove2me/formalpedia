-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.genCore_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:51:26.685503+00:00
-- url     : https://prove2.me/submissions/94ecc15f-c3cc-444d-a9aa-88bff8984178

import Mathlib
import Definitions.hex_05.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_FarRightC
import Definitions.hex_76.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ImportsAlt
import Definitions.hex_36.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_FarRightAlt
import Definitions.hex_ee.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ContinuousSecondCayleyBlockMap
import Definitions.hex_d0.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_GenCoreP
import Theorems.hex_bd.hex_6a.Thm_P2M_PositivityTheory_Rg_Sw_AbsSt_I_eq_of_sL__b3c523e9945b
import Theorems.hex_e7.hex_ee.Thm_P2M_PositivityTheory_Rg_Sw_AbsSt_hz_comb__0bbefb63d423
import Theorems.hex_99.hex_71.Thm_P2M_PositivityTheory_Rg_Sw_AbsSt_mulVec_sum__ab96c9352962
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_b7.hex_3f.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_left
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_Cont_CoeffAt_const_mul
import Theorems.hex_47.hex_d2.Thm_GlobalTheory_Cont_HolValueAt_div
import Theorems.hex_96.hex_21.Thm_GlobalTheory_Cont_IsExtAt_div
import Theorems.hex_4a.hex_68.Thm_GlobalTheory_Cont_IsMerExt_mono
import Theorems.hex_bc.hex_a4.Thm_GlobalTheory_Cont_ValueAt_const_mul
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.Cont.coeffAt_zero
attribute [local simp] GlobalTheory.Doubling.flatSec_self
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


section
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped NNReal
namespace PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw GlobalTheory.Cont
section
variable {m n : ℕ} {ε : Fin m → Bool} {c t : ℝ} {p q : ℕ} {e : ℤ} {sL : PX m n →ₗ[ℂ] (GR n → ℂ)}
  {ρ : GR n → PX m n →ₗ[ℂ] PX m n} {G : Type} [Group G] [TopologicalSpace G] {Pp Γ : Subgroup G} {ι : GR n →* G}
  {s₀ : ℂ} {Ht : G → ℝ≥0} {sec I : PX m n →ₗ[ℂ] (G → ℂ)}
end
private theorem ev_ne_lemma {f : ℂ → ℂ} (hf : Differentiable ℂ f) {a : ℂ} (ha : f a ≠ 0) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, f w ≠ 0 := by
  rcases (hf.analyticAt z).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    have hA : AnalyticOnNhd ℂ f Set.univ := fun w _ => hf.analyticAt w
    exact ha (hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ z) h (Set.mem_univ a))
  · exact h
private theorem merExt_lemma_2 {h F : ℂ → ℂ} {U : Set ℂ} {σ : ℝ} (hU : IsRightDomain U)
    (hF : MeromorphicOn F U) (hev : ∀ z, ∀ᶠ w in 𝓝[≠] z, σ < w.re → h w = F w) :
    IsMerExt h U (fun z => if σ < z.re then h z else F z) := by
  refine ⟨hU, fun z hz => (hF z hz).congr ?_, σ, fun z hz => ?_⟩
  · filter_upwards [hev z] with w hw
    split_ifs with h1
    · exact (hw h1).symm
    · rfl
  · have : σ < z.re := hz
    simp [this]
private theorem diffDet_lemma_3 {N : ℕ} {A : ℂ → Matrix (Fin N) (Fin N) ℂ}
    (h : ∀ i j, Differentiable ℂ fun w => A w i j) :
    Differentiable ℂ fun w => (A w).det := by
  have e : (fun w => (A w).det) = fun w => ∑ σ : Equiv.Perm (Fin N),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A w (σ i) i := funext fun w => Matrix.det_apply' _
  rw [e]
  fun_prop
private theorem diffAdj_lemma_4 {N : ℕ} {A : ℂ → Matrix (Fin N) (Fin N) ℂ}
    (h : ∀ i j, Differentiable ℂ fun w => A w i j) (i j : Fin N) :
    Differentiable ℂ fun w => (A w).adjugate i j := by
  simp only [Matrix.adjugate_apply]
  apply diffDet_lemma_3
  intro k l
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact differentiable_const _
  · exact h k l
end PositivityTheory.Rg.Sw.AbsSt
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped NNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw GlobalTheory.Cont
namespace PositivityTheory.Rg.Sw.AbsSt
theorem _root_.solution (hP : ProjOp) (hT : TSGenC) (hB : Basis) (hFar : FarRightC) (hS : SecZero) (hLC : LC)
    (hH : HolParam) (hG : Glue) : GenCore := by
  intro m n ε c t p q e sL ρ hL G _ _ _ _ _ _ Pp Γ ι s₀ Ht sec I hD hV P g
  show HolValueAt (fun z => GlobalTheory.Eis.cosetSum Pp Γ (hz Ht sec s₀ z P) g) s₀ (I P g)
  letI : MeasurableSpace (KR n) := borel (KR n)
  haveI : BorelSpace (KR n) := ⟨rfl⟩
  obtain ⟨W, hWfin, hPW, hWst, -⟩ := hL.kfin P
  obtain ⟨ν, κ, hν, hκ, hrep, hproj⟩ := hP m n ε c t p q e sL ρ hL W hWfin hWst
  haveI := hν
  obtain ⟨N, yy, QQ, cc, M, hQW, hPsum, hM0, hMd, hF0, hMrel⟩ :=
    hB m n ε c t p q e sL ρ hL W hWfin hWst ν κ hν hκ hrep hproj P hPW
  obtain ⟨σF, -, hFsum, hFrel⟩ := hFar m n ε c t p q e sL ρ hL G Pp Γ ι s₀ Ht sec I hD
  obtain ⟨U, d, E, σE, hUo, hUr, hs₀U, hd0, hEd, hEc, -, hEfar⟩ := hD.eis
  obtain ⟨r, Fv, hr, hFvc, hFvd, hFv0, hFvh⟩ := hV
  have hdd : Differentiable ℂ fun z => d.eval z := Polynomial.differentiable d
  obtain ⟨a, ha⟩ : ∃ a, d.eval a ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hd0 (Polynomial.funext fun x => by simpa using hc x)
  have hMdiff : ∀ i j, Differentiable ℂ fun z => M (z - s₀) i j :=
    fun i j => (hMd i j).comp (differentiable_id.sub_const s₀)
  have hDt : Differentiable ℂ fun z => (M (z - s₀)).det := diffDet_lemma_3 hMdiff
  have hadj : ∀ j i, Differentiable ℂ fun z => (M (z - s₀)).adjugate j i := diffAdj_lemma_4 hMdiff
  have hιc : ∀ i, Continuous fun y : KR n × ℂ => g * ι (↑y.1 * yy i) := fun i =>
    continuous_const.mul (hD.ιcont.comp ((continuous_subtype_val.comp continuous_fst).mul continuous_const))
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : Fin N → ℂ → ℂ, ∀ i z, Ψ i z = ∫ k, κ k * E z (g * ι (↑k * yy i)) ∂ν :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Fin N → ℂ → ℂ, ∀ i z, Λ i z = ∫ k, κ k * Fv z (g * ι (↑k * yy i)) ∂ν :=
    ⟨_, fun _ _ => rfl⟩
  have hΨU : ∀ i, DifferentiableOn ℂ (Ψ i) U := by
    intro i
    have hc : ContinuousOn (fun y : KR n × ℂ => κ y.1 * E y.2 (g * ι (↑y.1 * yy i))) (Set.univ ×ˢ U) := by
      refine (hκ.comp continuous_fst).continuousOn.mul ?_
      exact hEc.comp (continuous_snd.prodMk (hιc i)).continuousOn (fun y hy => ⟨hy.2, Set.mem_univ _⟩)
    have := (hH (KR n) ν Set.univ isCompact_univ (by simp) U
      (fun k z => κ k * E z (g * ι (↑k * yy i))) hUo hc (fun k _ => (hEd _).const_mul (κ k))).1
    convert this using 1
    funext z
    exact hΨ i z
  have hΛB : ∀ i, DifferentiableOn ℂ (Λ i) (Metric.ball s₀ r) := by
    intro i
    have hc : ContinuousOn (fun y : KR n × ℂ => κ y.1 * Fv y.2 (g * ι (↑y.1 * yy i)))
        (Set.univ ×ˢ Metric.ball s₀ r) := by
      refine (hκ.comp continuous_fst).continuousOn.mul ?_
      exact hFvc.comp (continuous_snd.prodMk (hιc i)).continuousOn (fun y hy => ⟨hy.2, Set.mem_univ _⟩)
    have := (hH (KR n) ν Set.univ isCompact_univ (by simp) (Metric.ball s₀ r)
      (fun k z => κ k * Fv z (g * ι (↑k * yy i))) Metric.isOpen_ball hc
      (fun k _ => (hFvd _).const_mul (κ k))).1
    convert this using 1
    funext z
    exact hΛ i z
  have key : ∀ w ∈ Metric.ball s₀ r, w ∈ U → d.eval w ≠ 0 → ∀ x, Fv w x = E w x / d.eval w := by
    intro w hwB hwU hdw x
    have hev : ∀ z, ∀ᶠ v in 𝓝[≠] z, σE < v.re →
        GlobalTheory.Eis.cosetSum Pp Γ (hz Ht sec s₀ v 1) x = E v x / d.eval v := fun z =>
      (ev_ne_lemma hdd ha z).mono fun v hv hre => by
        rw [(hEfar v hre).2 x, mul_div_cancel_left₀ _ hv]
        rfl
    have hmer : MeromorphicOn (fun z => E z x / d.eval z) U := fun z hz =>
      ((hEd x).analyticAt (hUo.mem_nhds hz)).meromorphicAt.div (hdd.analyticAt z).meromorphicAt
    have hext := (merExt_lemma_2 hUr hmer hev).isExtAt hwU
    have h1 := hext.holValueAt_iff.1 (hFvh x w hwB)
    have h2 : Tendsto (fun z => E z x / d.eval z) (𝓝[≠] w) (𝓝 (E w x / d.eval w)) :=
      (((hEd x).continuousOn.continuousAt (hUo.mem_nhds hwU)).div
        hdd.continuous.continuousAt hdw).tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [hev w] with v hv
    split_ifs with hh
    · exact (hv hh).symm
    · rfl
  have hΛ0 : ∀ j, Λ j s₀ = I (QQ j) g := by
    intro j
    rw [hΛ]
    simp only [hFv0]
    exact hT m n ε c t p q e sL ρ hL G Pp Γ ι s₀ Ht sec I hD W hWfin hWst ν κ hν hκ hrep hproj g
      (yy j) (QQ j) (hQW j) (hF0 j)
  have hIP : ∑ j, cc j * I (QQ j) g = I P g := by
    have hs : ∀ y, sL P y = sL (∑ j, cc j • QQ j) y := fun y => by
      rw [hPsum y]
      simp [map_sum, Finset.sum_apply]
    rw [I_eq_of_sL' hS hLC hL hD hs g]
    simp [map_sum, Finset.sum_apply]
  obtain ⟨NumL, hNumL⟩ : ∃ F : ℂ → ℂ, ∀ z,
      F z = ∑ j, cc j * ∑ i, (M (z - s₀)).adjugate j i * Λ i z := ⟨_, fun _ => rfl⟩
  obtain ⟨Num, hNum⟩ : ∃ F : ℂ → ℂ, ∀ z,
      F z = ∑ j, cc j * ∑ i, (M (z - s₀)).adjugate j i * Ψ i z := ⟨_, fun _ => rfl⟩
  have hNumU : DifferentiableOn ℂ Num U := by
    rw [show Num = fun z => ∑ j, cc j * ∑ i, (M (z - s₀)).adjugate j i * Ψ i z from funext hNum]
    exact DifferentiableOn.fun_sum fun j _ => (DifferentiableOn.fun_sum fun i _ =>
      (hadj j i).differentiableOn.mul (hΨU i)).const_mul (cc j)
  have hNumLB : DifferentiableOn ℂ NumL (Metric.ball s₀ r) := by
    rw [show NumL = fun z => ∑ j, cc j * ∑ i, (M (z - s₀)).adjugate j i * Λ i z from funext hNumL]
    exact DifferentiableOn.fun_sum fun j _ => (DifferentiableOn.fun_sum fun i _ =>
      (hadj j i).differentiableOn.mul (hΛB i)).const_mul (cc j)
  have hval : NumL s₀ / (M (s₀ - s₀)).det = I P g := by
    rw [hNumL, ← hIP]
    simp [hM0, Matrix.adjugate_one, Matrix.one_apply, hΛ0]
  have hΩc : ContinuousAt (fun z => NumL z / (M (z - s₀)).det) s₀ :=
    (hNumLB.continuousOn.continuousAt (Metric.ball_mem_nhds s₀ hr)).div
      hDt.continuous.continuousAt (by simp [hM0])
  have hformΩ : ∀ᶠ w in 𝓝[≠] s₀,
      Num w / (d.eval w * (M (w - s₀)).det) = NumL w / (M (w - s₀)).det := by
    filter_upwards [ev_ne_lemma hdd ha s₀, nhdsWithin_le_nhds
      (Filter.inter_mem (Metric.ball_mem_nhds s₀ hr) (hUo.mem_nhds hs₀U))] with w hdw hw
    have hΨw : ∀ i, Ψ i w = d.eval w * Λ i w := by
      intro i
      rw [hΨ, hΛ, ← integral_const_mul]
      congr 1
      funext k
      rw [key w hw.1 hw.2 hdw]
      field_simp
    have : Num w = d.eval w * NumL w := by
      rw [hNum, hNumL]
      simp only [hΨw, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [this, mul_div_mul_left _ _ hdw]
  have hfar : ∀ w, max σF σE < w.re → d.eval w ≠ 0 → (M (w - s₀)).det ≠ 0 →
      GlobalTheory.Eis.cosetSum Pp Γ (hz Ht sec s₀ w P) g = Num w / (d.eval w * (M (w - s₀)).det) := by
    intro w hw hdw hDw
    have hwF : σF < w.re := lt_of_le_of_lt (le_max_left _ _) hw
    have hwE : σE < w.re := lt_of_le_of_lt (le_max_right _ _) hw
    have hsplit : GlobalTheory.Eis.cosetSum Pp Γ (hz Ht sec s₀ w P) g =
        ∑ j, cc j * GlobalTheory.Eis.cosetSum Pp Γ (hz Ht sec s₀ w (QQ j)) g := by
      calc GlobalTheory.Eis.cosetSum Pp Γ (hz Ht sec s₀ w P) g
          = ∑' q, ∑ j, cc j * GlobalTheory.Eis.term Pp Γ (hz Ht sec s₀ w (QQ j)) g q :=
            tsum_congr fun q => hz_comb' hD hPsum w _
        _ = ∑ j, ∑' q, cc j * GlobalTheory.Eis.term Pp Γ (hz Ht sec s₀ w (QQ j)) g q :=
            Summable.tsum_finsetSum fun j _ => (hFsum (QQ j) g w hwF).mul_left (cc j)
        _ = _ := Finset.sum_congr rfl fun j _ => tsum_mul_left
    have hΦ : ∀ i, ∫ k, κ k * GlobalTheory.Eis.cosetSum Pp Γ (hz Ht sec s₀ w 1) (g * ι (↑k * yy i)) ∂ν =
        ∑ l, M (w - s₀) i l * GlobalTheory.Eis.cosetSum Pp Γ (hz Ht sec s₀ w (QQ l)) g :=
      fun i => hFrel ν κ N yy QQ M hν hκ hMrel w hwF g i
    have hΨd : ∀ i, Ψ i w = d.eval w *
        ∫ k, κ k * GlobalTheory.Eis.cosetSum Pp Γ (hz Ht sec s₀ w 1) (g * ι (↑k * yy i)) ∂ν := by
      intro i
      rw [hΨ, ← integral_const_mul]
      congr 1
      funext k
      rw [(hEfar w hwE).2]
      exact mul_left_comm _ _ _
    have hinner : ∀ j, ∑ i, (M (w - s₀)).adjugate j i * Ψ i w =
        d.eval w * ((M (w - s₀)).det * GlobalTheory.Eis.cosetSum Pp Γ (hz Ht sec s₀ w (QQ j)) g) := by
      intro j
      simp only [hΨd, hΦ]
      have : ∑ i, (M (w - s₀)).adjugate j i * (d.eval w *
            ∑ l, M (w - s₀) i l * GlobalTheory.Eis.cosetSum Pp Γ (hz Ht sec s₀ w (QQ l)) g) =
          d.eval w * ∑ i, (M (w - s₀)).adjugate j i *
            ∑ l, M (w - s₀) i l * GlobalTheory.Eis.cosetSum Pp Γ (hz Ht sec s₀ w (QQ l)) g := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, mulVec_sum', Matrix.adjugate_mul]
      simp [Matrix.smul_apply, Matrix.one_apply]
    rw [hsplit, hNum]
    have hsum : ∑ j, cc j * ∑ i, (M (w - s₀)).adjugate j i * Ψ i w =
        (d.eval w * (M (w - s₀)).det) * ∑ j, cc j * GlobalTheory.Eis.cosetSum Pp Γ (hz Ht sec s₀ w (QQ j)) g := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hinner]; ring
    rw [hsum, mul_div_cancel_left₀ _ (mul_ne_zero hdw hDw)]
  have hmerF : MeromorphicOn (fun z => Num z / (d.eval z * (M (z - s₀)).det)) U := fun z hz =>
    (hNumU.analyticAt (hUo.mem_nhds hz)).meromorphicAt.div ((hdd.mul hDt).analyticAt z).meromorphicAt
  have hevm : ∀ z, ∀ᶠ w in 𝓝[≠] z, max σF σE < w.re →
      GlobalTheory.Eis.cosetSum Pp Γ (hz Ht sec s₀ w P) g = Num w / (d.eval w * (M (w - s₀)).det) := by
    intro z
    filter_upwards [ev_ne_lemma hdd ha z, ev_ne_lemma hDt (a := s₀) (by simp [hM0]) z] with w h1 h2 h3
    exact hfar w h3 h1 h2
  have hext := (merExt_lemma_2 hUr hmerF hevm).isExtAt hs₀U
  refine hext.holValueAt_iff.2 ?_
  have hΩt : Tendsto (fun z => NumL z / (M (z - s₀)).det) (𝓝[≠] s₀) (𝓝 (I P g)) := by
    rw [← hval]
    exact hΩc.tendsto.mono_left nhdsWithin_le_nhds
  refine hΩt.congr' ?_
  filter_upwards [hformΩ, hevm s₀] with w h1 h2
  split_ifs with hh
  · rw [h2 hh, h1]
  · rw [h1]
end PositivityTheory.Rg.Sw.AbsSt
