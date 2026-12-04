-- Prove2me | solution 1 for GlobalTheory.Mem.PreXModel.exists_preX_host
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:42:31.911479+00:00
-- url     : https://prove2.me/submissions/d265ad05-cd40-4fa5-82ae-35e66383ed27

import Mathlib
import Definitions.hex_c4.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SpreadLe
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_83.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHcParamCodeWord
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelevelCoprimeOfModOne
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_38.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModulusBbDisjoint
import Definitions.hex_b1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AuxiliaryFrameNormalizedSpaces
import Definitions.hex_08.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleRanksRankComplement
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_3c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormNonnegOfImagQuadratic
import Definitions.hex_00.hex_6c.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsHost
import Definitions.hex_ff.hex_cd.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_MuParallel
import Definitions.hex_4b.hex_03.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsPreDataDyadicFrame
import Theorems.hex_79.hex_ec.Thm_GlobalTheory_Mem_PreXModel_mod_of_modEq
import Theorems.hex_0b.hex_6f.Thm_GlobalTheory_Mem_PreXModel_win_eq
import Theorems.hex_e7.hex_d6.Thm_GlobalTheory_Mem_PreXModel_exists_primes
import Theorems.hex_54.hex_88.Thm_Formalism_BasicNotions_bridge_star_holds
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ba.hex_5c.Thm_GlobalTheory_HostSplit_ncard_placesOver
import Theorems.hex_b7.hex_7d.Thm_GlobalTheory_HostSplit_split_of_one_mod
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_90.hex_9f.Thm_GlobalTheory_Mem_Pre_pde_split
import Theorems.hex_2d.hex_95.Thm_GlobalTheory_Mem_card_Tau
import Theorems.hex_88.hex_a6.Thm_GlobalTheory_Mem_host_cmData
import Theorems.hex_01.hex_72.Thm_GlobalTheory_exists_hcParam_codeWord
import Theorems.hex_f7.hex_0c.Thm_GlobalTheory_host_relevel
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
import Theorems.hex_80.hex_42.Thm_UpperTheory_Host_muQ_const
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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


section
noncomputable section
namespace GlobalTheory.Mem.PreXModel
open Formalism.BasicNotions NumberField IsDedekindDomain
private theorem coprime_of_mod_one {x a b c : ℕ} (h : x % (a * b * c) = 1) : Nat.Coprime x a := by
  have h1 : Nat.Coprime x (a * b * c) := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, h]; exact Nat.gcd_one_left _
  exact h1.coprime_dvd_right ((dvd_mul_right a b).mul_right c)
end GlobalTheory.Mem.PreXModel
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.PreXModel
open Formalism.BasicNotions NumberField IsDedekindDomain
namespace GlobalTheory.Mem.PreXModel
theorem _root_.solution (hP : NormPrimes) (hS : SpacesExist) (R : Ranks) (H₀ : Host R) :
    ∃ B : Pre, B.R = R ∧ HEq B.host.toHostAx H₀.toHostAx ∧ Nontrivial B.Word ∧ Nonempty (PreX B) := by
  obtain ⟨H, hcc, hH⟩ : ∃ H : Host R, H.ccK = ⊤ ∧ H.toHostAx = H₀.toHostAx := ⟨UpperTheory.Host.withTop H₀, rfl, rfl⟩
  obtain ⟨g, π, p, p', hg, hg01, hg1p, hpp', hp, hp', hp15, hp15', hpc, hpc', hgc, hπK, hπn, hπc, hgbig, hBB, hc1⟩ :=
    exists_primes hP R H
  obtain ⟨P, hPv, hPb, hPe, hPu⟩ := GlobalTheory.exists_hcParam_codeWord R 2 0 (R.t + 3) le_rfl le_rfl

  obtain ⟨A, hA⟩ : ∃ A : ℕ, ∀ u : Bool, ∀ j, j ≤ R.m → ((Formalism.BasicNotions.Examples₂.lamOf (P fun _ => u) j).spread : ℝ) ≤ A := by
    have hfin : (Set.range fun x : Bool × Fin (R.m + 1) => ((Formalism.BasicNotions.Examples₂.lamOf (P fun _ => x.1) x.2).spread : ℝ)).Finite :=
      Set.finite_range _
    obtain ⟨b, hb⟩ := hfin.bddAbove
    obtain ⟨A, hA⟩ := exists_nat_ge b
    exact ⟨A, fun u j hj => (hb ⟨(u, ⟨j, by omega⟩), rfl⟩).trans hA⟩
  set a : ℕ := A + (2 * R.f * R.N R.m + 1) with ha
  have hM0 : H.QS * H.q * H.d * (g 0 * g 1) ^ 2 ≠ 0 :=
    mul_ne_zero (by omega) (pow_ne_zero _ (mul_ne_zero (hg 0).ne_zero (hg 1).ne_zero))
  obtain ⟨πT, T, hT, hTN, hTK, hTn, hTc, hTm⟩ := hP R H _ 1 (4 * a + p') hM0 (Nat.coprime_one_left _)
  have hTcond : T % (H.QS * H.q * H.d) = 1 := mod_of_modEq hc1 (dvd_mul_right _ _) (by simpa using hTm)
  have hpg : ∀ i, p ≠ g i ∧ p' ≠ g i := by
    intro i; fin_cases i
    · exact ⟨(by omega : p ≠ g 0), (by omega : p' ≠ g 0)⟩
    · exact ⟨(by omega : p ≠ g 1), (by omega : p' ≠ g 1)⟩
  have hQS : ∀ x ∈ insert (g 0) (insert (g 1) (insert p (insert p' ({T} : Finset ℕ)))), Nat.Coprime x H.QS := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h | h | h <;> rw [h]
    exacts [coprime_of_mod_one (hgc 0), coprime_of_mod_one (hgc 1), coprime_of_mod_one hpc, coprime_of_mod_one hpc',
      coprime_of_mod_one hTcond]
  obtain ⟨hg', hne, lv, hl, hp1, hp2, hpp, hpl, hm, hpg', hco, hcs, hlv, -⟩ :=
    GlobalTheory.host_relevel R H hcc g p p' {T} hg hg01.ne hp hp' hpp'.ne hp15 hp15' hpg hQS
  let H' : Host R := { H with levelPrimes := lv, g := g, g_prime := hg', g_ne := hne, g_level := hl, pde := p, pde' := p', pde_prime := hp1, pde'_prime := hp2, pde_ne := hpp, pde_level := hpl, pde_mod := hm, pde_ne_g := hpg', ccK_coprime := hco, level_coprimeS := hcs }
  have hsplit := GlobalTheory.HostSplit.split_of_one_mod R H'
  letI := H'.cmStar
  have hstar : star (πT : H'.E) * (πT : H'.E) = (T : H'.E) := by
    have h1 : star (πT : H'.E) = H'.conj (πT : H'.E) := bridge_star_holds R H' _
    rw [h1, mul_comm]; exact hTn
  obtain ⟨S, hST, hSY, hSA, hSV, hSz⟩ := hS R H'.F H'.E (host_cmData R H') T hT (πT : H'.E) hstar
  have hk := R.m_add_three_le_k
  have hm2 := R.two_le_m
  have hf : 0 < R.f := by unfold Ranks.f Ranks.n; positivity
  have hfk : (0 : ℝ) < (R.f : ℝ) * R.k := by
    have : 0 < R.k := by omega
    positivity
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT.pos
  have hTc' : πT - 1 ∈ Ideal.span {((H.QS * H.q * H.d * (g 0 * g 1) ^ 2 : ℕ) : 𝓞 H.E)} := by simpa using hTc
  let B : Pre :=
    { R := R
      host := H'
      sp := S
      Y_sigval := hSY
      auxiliaryFrame := hSA
      V_pos := hSV
      z_norm := hSz
      ccK_top := hcc
      BB_disj := hBB
      level_cond := by
        intro x hx
        have hx' : x ∈ insert (g 0) (insert (g 1) (insert p (insert p' ({T} : Finset ℕ)))) := hlv ▸ hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with h | h | h | h | h <;> rw [h]
        exacts [⟨hg 0, hgc 0⟩, ⟨hg 1, hgc 1⟩, ⟨hp, hpc⟩, ⟨hp', hpc'⟩, ⟨hT, hTcond⟩]
      Word := Bool
      u₀ := false
      hc := fun _ => P fun _ => false
      hcW := fun u _ => P fun _ => u
      hcW_base := rfl
      hcW_v := fun u _ => funext fun i => by rw [hPv, hPv]
      hcW_b := fun u _ => funext fun i => by rw [hPb, hPb]
      hcW_e := fun u _ => funext fun i => by rw [hPe, hPe]
      hcW_first := fun u _ h => by rw [hPu, hPu]; simp
      hcW_last := fun u _ h => by
        rw [hPu, hPu]
        have : ¬ (R.k - 1 = 0) := by omega
        simp [this]
      T := fun _ => T
      T_level := fun _ => by
        show T ∈ lv
        rw [hlv]; simp
      T_norm := fun _ => ⟨πT, hTK, hTn, hTc'⟩
      sp_T := hST
      cOf := fun _ => 1
      cOf_ne := fun _ => one_ne_zero
      cOf_eq := fun _ => by simp
      T_ne_pde := fun _ => ⟨(by omega : T ≠ p), (by omega : T ≠ p')⟩
      duStar := fun _ => 1
      duStar_pos := fun _ => one_pos
      Dstar := (T : ℝ) ^ ((R.f : ℝ) * R.k) * 4
      Dstar_pos := by positivity
      GamP := 2
      one_lt_gammaP := by norm_num
      T_win := fun _ => by
        rw [win_eq _ hT0 _ hfk]
        refine ⟨le_rfl, ?_⟩
        have : (0 : ℝ) ≤ 1 / ((R.f : ℝ) * R.k) * T := by positivity
        linarith }
  refine ⟨B, rfl, heq_of_eq hH, inferInstanceAs (Nontrivial Bool), ⟨?_⟩⟩
  exact
    { piG := π
      piG_K := hπK
      piG_norm := hπn
      piG_cong := hπc
      piT := fun _ => πT
      piT_K := fun _ => hTK
      piT_norm := fun _ => hTn
      piT_cong := fun _ => Ideal.mem_span_singleton.1 hTc'
      pde_split := ⟨(GlobalTheory.HostSplit.ncard_placesOver H'.E hp).symm.trans (hsplit _ hp hpc).1,
        (GlobalTheory.HostSplit.ncard_placesOver H'.E hp').symm.trans (hsplit _ hp' hpc').1⟩
      ccK_top := hcc
      e_even := fun j => UpperTheory.Host.muQ_const H' fun _ => ((P fun _ => false).e_int j).choose_spec
      hcW_inj := by
        have hne : Nonempty (Tau R) := Fintype.card_pos_iff.1 (by rw [card_Tau H']; exact hf)
        obtain ⟨τ⟩ := hne
        intro u u' h
        have h1 : (P fun _ => u).u ⟨1, by omega⟩ = (P fun _ => u').u ⟨1, by omega⟩ := by
          have h0 : (P fun _ => u) = (P fun _ => u') := congrFun h τ
          rw [h0]
        rw [hPu, hPu] at h1
        have h2 : ¬ (1 = R.k - 1) := by omega
        change u = u'
        cases u <;> cases u' <;> simp [h2] at h1 ⊢ <;> linarith
      a := a
      g_big := fun i => by
        show 2 * R.f * R.k < g i - 1
        fin_cases i
        · show _ < g 0 - 1; omega
        · show _ < g 1 - 1; omega
      T_gt := fun _ => by
        show 4 * (a : ℝ) < T
        exact_mod_cast (by omega : 4 * a < T)
      a_gt := by
        show ((2 * R.f * R.N R.m + 1 : ℕ) : ℝ) < 4 * (a : ℝ)
        exact_mod_cast (by omega : 2 * R.f * R.N R.m + 1 < 4 * a)
      spread_le := fun u j hj _ => by
        refine (hA u j hj).trans ?_
        show (A : ℝ) ≤ 2 * (a : ℝ)
        exact_mod_cast (by omega : A ≤ 2 * a) }
end GlobalTheory.Mem.PreXModel
