-- Prove2me | solution 1 for Formalism.IndefR.Fin.rat_of_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:51:04.095672+00:00
-- url     : https://prove2.me/submissions/fcd5474f-aba6-48f7-b072-b988d40d9f44

import Definitions.hex_d3.hex_d6.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharStd
import Definitions.hex_f4.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharCompl
import Definitions.hex_e7.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharDual
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_53.hex_ec.Thm_Formalism_IndefR_Fin_psi_cont
import Theorems.hex_7c.hex_e1.Thm_Formalism_IndefR_Fin_psi_nondeg
import Theorems.hex_55.hex_dc.Thm_Formalism_IndefR_Fin_psi_norm
import Theorems.hex_22.hex_fc.Thm_Formalism_IndefR_PHeisFC_ad_exU
import Theorems.hex_37.hex_55.Thm_Formalism_IndefR_PHeisFC_fundamental_set_subset_compact
import Theorems.hex_7a.hex_cf.Thm_Formalism_IndefR_PHeisTh_eq_one_of_re_pow_gt
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Topology Filter
open scoped TensorProduct ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
namespace Formalism.IndefR.Fin
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (a : AF D.host.F)
    (ha : ∀ q : D.host.F, ψ (algebraMap D.host.F (AF D.host.F) q * a) = 1) :
    ∃ q : D.host.F, a = algebraMap D.host.F (AF D.host.F) q := by
  classical
  let P : Set (AF D.host.F) := {c | ∀ q : D.host.F, ψ (algebraMap D.host.F (AF D.host.F) q * c) = 1}
  have hPF : ∀ q : D.host.F, algebraMap D.host.F (AF D.host.F) q ∈ P := fun q q' => by
    rw [← map_mul]; exact hψ.1.2.2.1 _
  have hPadd : ∀ c c', c ∈ P → c' ∈ P → c + c' ∈ P := fun c c' hc hc' q => by
    rw [mul_add, AddChar.map_add_eq_mul, hc q, hc' q, one_mul]
  have hPneg : ∀ c, c ∈ P → -c ∈ P := fun c hc q => by
    rw [mul_neg, AddChar.map_neg_eq_inv, hc q, inv_one]
  have hPsmul : ∀ (q : D.host.F) c, c ∈ P → algebraMap D.host.F (AF D.host.F) q * c ∈ P := fun q c hc q' => by
    rw [← mul_assoc, ← map_mul]; exact hc _
  have hPclosed : IsClosed P := by
    have : P = ⋂ q : D.host.F, (fun c => ψ (algebraMap D.host.F (AF D.host.F) q * c)) ⁻¹' {1} := by
      ext c; simp [P]
    rw [this]
    exact isClosed_iInter fun q => isClosed_singleton.preimage
      ((psi_cont hψ).comp (continuous_const.mul continuous_id))
  obtain ⟨K, hK, hF0K⟩ := Formalism.IndefR.PHeisFC.fundamental_set_subset_compact D.host.F

  have hN : ∀ᶠ c in 𝓝 (0 : AF D.host.F), ∀ k ∈ K, 1 / 2 < (ψ (c * k)).re := by
    refine hK.eventually_forall_of_forall_eventually fun k _ => ?_
    have hcont : Continuous fun p : AF D.host.F × AF D.host.F => (ψ (p.1 * p.2)).re :=
      Complex.continuous_re.comp ((psi_cont hψ).comp (continuous_fst.mul continuous_snd))
    have h0 : (1 / 2 : ℝ) < (ψ ((0, k).1 * (0, k).2)).re := by
      simp only [zero_mul, AddChar.map_zero_eq_one, Complex.one_re]; norm_num
    exact continuousAt_const.eventually_lt hcont.continuousAt h0

  have hdisc : ∀ᶠ c in 𝓝 (0 : AF D.host.F), c ∈ P → c = 0 := by
    filter_upwards [hN] with c hc hcP
    refine psi_nondeg hψ c fun y => ?_
    obtain ⟨q, hq, -⟩ := Formalism.IndefR.PHeisFC.ad_exU D.host.F y
    have hy : ∀ n : ℕ, ψ (c * (n • y)) = ψ (c * y) ^ n := fun n => by
      rw [mul_smul_comm, ← AddChar.map_nsmul_eq_pow]
    have hre : ∀ z : AF D.host.F, 1 / 2 < (ψ (c * z)).re := fun z => by
      obtain ⟨q', hq', -⟩ := Formalism.IndefR.PHeisFC.ad_exU D.host.F z
      have e : c * z = algebraMap D.host.F (AF D.host.F) (-q') * c + c * (algebraMap D.host.F (AF D.host.F) q' + z) := by
        rw [map_neg]; ring
      rw [e, AddChar.map_add_eq_mul, hcP (-q'), one_mul]
      exact hc _ (hF0K hq')
    refine Formalism.IndefR.PHeisTh.eq_one_of_re_pow_gt _ (psi_norm hψ _) fun n => ?_
    rw [← hy n]; exact hre _
  obtain ⟨N, hN0, hNP⟩ : ∃ N ∈ 𝓝 (0 : AF D.host.F), ∀ c ∈ N, c ∈ P → c = 0 := ⟨_, hdisc, fun c hc => hc⟩
  obtain ⟨U, hUN, hUo, hU0⟩ := mem_nhds_iff.1 hN0

  have hfin : (P ∩ K).Finite := by
    have hcpt : IsCompact (P ∩ K) := hK.inter_left hPclosed
    refine hcpt.finite ⟨?_⟩
    refine discreteTopology_iff_isOpen_singleton.2 fun x => ?_
    refine ⟨(fun z => z - (x : AF D.host.F)) ⁻¹' U, hUo.preimage (continuous_id.sub continuous_const), ?_⟩
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hy
      have hyx : (y : AF D.host.F) - x ∈ P := by
        have := hPadd _ _ y.2.1 (hPneg _ x.2.1); rwa [← sub_eq_add_neg] at this
      exact Subtype.ext (sub_eq_zero.1 (hNP _ (hUN hy) hyx))
    · rintro rfl; simpa using hU0

  by_contra hnot
  push Not at hnot
  have hrep : ∀ q : D.host.F, ∃ r : D.host.F, algebraMap D.host.F (AF D.host.F) r + algebraMap D.host.F (AF D.host.F) q * a ∈ Formalism.IndefR.PHeisFC.F0 D.host.F :=
    fun q => (Formalism.IndefR.PHeisFC.ad_exU D.host.F _).exists
  choose r hr using hrep
  let g : D.host.F → AF D.host.F := fun q => algebraMap D.host.F (AF D.host.F) (r q) + algebraMap D.host.F (AF D.host.F) q * a
  have hgP : ∀ q, g q ∈ P ∩ K := fun q =>
    ⟨hPadd _ _ (hPF _) (hPsmul _ _ ha), hF0K (hr q)⟩
  have hginj : Function.Injective g := by
    intro q q' hqq
    by_contra hne
    apply hnot ((r q' - r q) / (q - q'))
    have hsub : q - q' ≠ 0 := sub_ne_zero.2 hne
    have e : algebraMap D.host.F (AF D.host.F) (q - q') * a = algebraMap D.host.F (AF D.host.F) (r q' - r q) := by
      simp only [g] at hqq
      rw [map_sub, map_sub, sub_mul]
      linear_combination hqq
    calc a = algebraMap D.host.F (AF D.host.F) (1 / (q - q')) * (algebraMap D.host.F (AF D.host.F) (q - q') * a) := by
          rw [← mul_assoc, ← map_mul, one_div_mul_cancel hsub, map_one, one_mul]
      _ = algebraMap D.host.F (AF D.host.F) (1 / (q - q')) * algebraMap D.host.F (AF D.host.F) (r q' - r q) := by rw [e]
      _ = algebraMap D.host.F (AF D.host.F) ((r q' - r q) / (q - q')) := by
          rw [← map_mul]; congr 1; field_simp
  exact (Set.infinite_of_injective_forall_mem hginj hgP) hfin
end Formalism.IndefR.Fin
