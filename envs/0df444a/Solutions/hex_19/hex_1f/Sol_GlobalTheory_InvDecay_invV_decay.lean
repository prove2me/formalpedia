-- Prove2me | solution 1 for GlobalTheory.InvDecay.invV_decay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:29:05.347059+00:00
-- url     : https://prove2.me/submissions/e17cf43e-e2d0-4ff3-94ce-fce2812ac5fa

import Mathlib
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_f6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrandPeriodic
import Definitions.hex_0c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InverseAdelicThetaTransformRapidDecay
import Theorems.hex_d3.hex_4f.Thm_GlobalTheory_InvDecay_fstA_add_embR
import Theorems.hex_0b.hex_44.Thm_GlobalTheory_InvDecay_isRealLine_lineM
import Theorems.hex_69.hex_9a.Thm_GlobalTheory_InvDecay_norm_le_sum
import Theorems.hex_0f.hex_c4.Thm_GlobalTheory_InvDecay_invV_bdd
import Theorems.hex_4a.hex_14.Thm_GlobalTheory_InvDecay_invV_deriv
import Theorems.hex_70.hex_af.Thm_GlobalTheory_InvDecay_norm_invV_deriv
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SWQ GlobalTheory.ThetaTransform
open scoped Matrix Classical
noncomputable section
open GlobalTheory GlobalTheory.InvDecay
namespace GlobalTheory.InvDecay
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (N : ℕ) [Invertible (2 : AF F)] (ψ : AddChar (AF F) ℂ)
    (lam : InfinitePlace F → ℝ) (ν : Measure (AF F)), Ctx ψ lam ν (half F N) →
    ∀ 𝓓 : Set (Fin N → AF F), IsAddFundamentalDomain (ratSub F N) 𝓓 (muV N ν) → muV N ν 𝓓 = 1 →
    ∀ 𝒱 : Set (VA F N → ℂ), (∀ f ∈ 𝒱, QuasiV ψ f ∧ ∃ C : ℝ, ∀ w, ‖f w‖ ≤ C) →
    (∀ f ∈ 𝒱, ∀ M : ℝ →+ VA F N, IsRealLine M → ∃ f' ∈ 𝒱, ∀ x,
      HasDerivAt (fun t : ℝ => invV ψ ν 𝓓 (heisV ψ (M t) f) x) (invV ψ ν 𝓓 f' x) 0) →
    ∀ f ∈ 𝒱, ∀ (x : Fin N → AF F) (k : ℕ), ∃ C : ℝ,
      ∀ t : Fin N → mixedEmbedding.mixedSpace F, ‖t‖ ^ k * ‖invV ψ ν 𝓓 f (x + embR t)‖ ≤ C := by
  intro F _ _ N _ ψ lam ν hC 𝓓 hD h1 𝒱 hV hder
  obtain ⟨hTR, hchar, hL, hcov, -⟩ := hC
  have key : ∀ f ∈ 𝒱, ∀ (l : Fin N) (w₀ : {w : InfinitePlace F // w.IsReal}), ∃ f' ∈ 𝒱, ∀ z,
      invV ψ ν 𝓓 f' z =
        (((2 * Real.pi * (lam w₀.1 * rc w₀ (fstA F (z l)))) : ℝ) * Complex.I) * invV ψ ν 𝓓 f z := by
    intro f hf l w₀
    obtain ⟨f', hf', hd⟩ := hder f hf (lineM l w₀) (isRealLine_lineM l w₀)
    exact ⟨f', hf', fun z => invV_deriv hL hcov hD (hV f hf).1 l w₀ z (hd z)⟩
  have main : ∀ k : ℕ, ∀ f ∈ 𝒱, ∀ x : Fin N → AF F, ∃ C : ℝ,
      ∀ t : Fin N → mixedEmbedding.mixedSpace F, ‖t‖ ^ k * ‖invV ψ ν 𝓓 f (x + embR t)‖ ≤ C := by
    intro k
    induction k with
    | zero =>
      intro f hf x
      obtain ⟨-, C, hCf⟩ := hV f hf
      exact ⟨C, fun t => by rw [pow_zero, one_mul]; exact invV_bdd hchar.2.1 h1 hCf _⟩
    | succ k ih =>
      intro f hf x
      choose f' hf' hrel using key f hf
      choose C' hC' using fun (p : Fin N × {w : InfinitePlace F // w.IsReal}) => ih (f' p.1 p.2) (hf' p.1 p.2) x
      obtain ⟨C₀, hC₀⟩ := ih f hf x
      refine ⟨∑ l, ∑ w₀ : {w : InfinitePlace F // w.IsReal},
        (C' (l, w₀) / (2 * Real.pi * |lam w₀.1|) + |rc w₀ (fstA F (x l))| * C₀), fun t => ?_⟩
      set g := ‖invV ψ ν 𝓓 f (x + embR t)‖ with hgdef
      have hg : 0 ≤ g := norm_nonneg _
      have term : ∀ l w₀, |(t l).1 w₀| * (‖t‖ ^ k * g) ≤
          C' (l, w₀) / (2 * Real.pi * |lam w₀.1|) + |rc w₀ (fstA F (x l))| * C₀ := by
        intro l w₀
        have hn := norm_invV_deriv l w₀ (x + embR t) (hrel l w₀ (x + embR t))
        have hrc : rc w₀ (fstA F ((x + embR t) l)) = rc w₀ (fstA F (x l)) + (t l).1 w₀ := by
          rw [fstA_add_embR, rc, rc, map_add, RingEquiv.apply_symm_apply]; rfl
        rw [hrc, ← hgdef] at hn
        have ha : 0 < 2 * Real.pi * |lam w₀.1| := by
          have := hL.1 w₀.1
          positivity
        have hb := hC' (l, w₀) t
        simp only at hb
        rw [hn] at hb
        have htri : |(t l).1 w₀| ≤ |rc w₀ (fstA F (x l)) + (t l).1 w₀| + |rc w₀ (fstA F (x l))| := by
          have := abs_sub (rc w₀ (fstA F (x l)) + (t l).1 w₀) (rc w₀ (fstA F (x l)))
          simpa using this
        have hP : 0 ≤ ‖t‖ ^ k * g := by positivity
        calc |(t l).1 w₀| * (‖t‖ ^ k * g)
            ≤ (|rc w₀ (fstA F (x l)) + (t l).1 w₀| + |rc w₀ (fstA F (x l))|) * (‖t‖ ^ k * g) :=
              mul_le_mul_of_nonneg_right htri hP
          _ = |rc w₀ (fstA F (x l)) + (t l).1 w₀| * (‖t‖ ^ k * g) +
                |rc w₀ (fstA F (x l))| * (‖t‖ ^ k * g) := by ring
          _ ≤ _ := by
            refine add_le_add ((le_div_iff₀ ha).2 ?_) (mul_le_mul_of_nonneg_left (hC₀ t) (abs_nonneg _))
            calc |rc w₀ (fstA F (x l)) + (t l).1 w₀| * (‖t‖ ^ k * g) * (2 * Real.pi * |lam w₀.1|)
                = ‖t‖ ^ k * (2 * Real.pi * |lam w₀.1| * |rc w₀ (fstA F (x l)) + (t l).1 w₀| * g) := by ring
              _ ≤ C' (l, w₀) := hb
      calc ‖t‖ ^ (k + 1) * g = ‖t‖ * (‖t‖ ^ k * g) := by ring
        _ ≤ (∑ l, ∑ w₀ : {w : InfinitePlace F // w.IsReal}, |(t l).1 w₀|) * (‖t‖ ^ k * g) :=
            mul_le_mul_of_nonneg_right (norm_le_sum hTR t) (by positivity)
        _ = ∑ l, ∑ w₀ : {w : InfinitePlace F // w.IsReal}, |(t l).1 w₀| * (‖t‖ ^ k * g) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun l _ => Finset.sum_mul _ _ _
        _ ≤ _ := Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun w₀ _ => term l w₀
  exact fun f hf x k => main k f hf x
end GlobalTheory.InvDecay
