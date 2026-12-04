-- Prove2me | solution 1 for GlobalTheory.GridChars.exists_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:27:33.650971+00:00
-- url     : https://prove2.me/submissions/7db89ed2-6014-45d9-bdb4-2f686077193c

import Mathlib
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_73.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHeckeCharTrivOnRealSubfieldInfinityType
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_7c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCmAdeleUnitCharacterReadingHeckeChar
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_54.hex_e7.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_ResidueEisenstein
import Definitions.hex_8c.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_WAddOneLtOfDvd
import Definitions.hex_27.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeOfMemChiGridBadPlaces
import Theorems.hex_8d.hex_7c.Thm_GlobalTheory_GridChars_continuous_of_level
import Theorems.hex_29.hex_c4.Thm_GlobalTheory_GridChars_exists_hecke_level
import Theorems.hex_b7.hex_5e.Thm_GlobalTheory_GridChars_coprime_card
import Theorems.hex_4a.hex_ad.Thm_GlobalTheory_GridChars_exists_wild
import Theorems.hex_0b.hex_40.Thm_GlobalTheory_GridChars_exists_tame_par
import Theorems.hex_a1.hex_5e.Thm_GlobalTheory_GridChars_not_conjPl_self
import Theorems.hex_08.hex_88.Thm_GlobalTheory_GridChars_torsion_order_lt_auxiliary_prime
import Theorems.hex_46.hex_2a.Thm_GlobalTheory_GridChars_natCast_mem_under
import Theorems.hex_69.hex_dc.Thm_GlobalTheory_GridChars_exists_prime_of_mem_chiGridBadPlaces
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_43.hex_ba.Thm_GlobalTheory_ChiGrid_Places_mem_S0_of_sum_eq
import Theorems.hex_38.hex_e4.Thm_GlobalTheory_ChiGrid_Places_under_w
import Theorems.hex_10.hex_b6.Thm_GlobalTheory_ChiGrid_leastSplitAuxiliaryPrimeThetaChain_spec
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_ad.hex_2f.Thm_GlobalTheory_Mem_Chr_under_eq_iff_conjPl
import Theorems.hex_86.hex_93.Thm_GlobalTheory_Mem_HostCM_host_cm
import Theorems.hex_6b.hex_4a.Thm_GlobalTheory_ModelChar_continuous_of_tameLoc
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
noncomputable section
open GlobalTheory GlobalTheory.GridChars
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links GlobalTheory.ChiGrid
open IsDedekindDomain NumberField Formalism.L2.Host GlobalTheory.Mem.Chr
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.GridChars
theorem _root_.solution (D : D7) (T : Type) (L : LevCh D T) (P : Places L) (h0 : P.v0 ∉ S1 D) (e : D.what₂.Tau → ℤ) :
    ∃ χ : HChar D.host.E, χ.IsUnitary ∧ χ.TrivOn D.host.F ∧ χ.HasInf (embTau D) (fun τ => 2 * e τ) ∧
      (∀ Q : HeightOneSpectrum (𝓞 D.host.E), Q.under (𝓞 D.host.F) ∉ P.S0 → χ.UnrAt Q) ∧
      (∀ Q : HeightOneSpectrum (𝓞 D.host.E), Q.under (𝓞 D.host.F) ∈ S1 D → (χ.LevelLe Q 2 ∧ ¬ χ.LevelLe Q 1) ∧
        ∀ x : (Q.adicCompletion D.host.E)ˣ, x ^ (Nat.card (𝓞 D.host.E ⧸ Q.asIdeal) - 1) = 1 → χ.loc Q x = 1) ∧
      ∀ Q : HeightOneSpectrum (𝓞 D.host.E), Q.under (𝓞 D.host.F) = P.v0 → χ.LevelLe Q 1 ∧ ¬ χ.UnrAt Q := by
  classical
  obtain ⟨c, hc, hcm, -⟩ := GlobalTheory.Mem.HostCM.host_cm D.R D.host
  have hcm' : CMData D.host.F c (embTau D) :=
    ⟨hcm.real, hcm.cplx, hcm.rank, hcm.ne, hcm.bij.comp D.eTau.bijective⟩
  have hW : ∀ w ∈ P.W0, ∃ v ∈ P.S0, P.w v = w := fun w hw => Finset.mem_image.1 hw
  have hW' : ∀ v ∈ P.S0, P.w v ∈ P.W0 := fun v hv => Finset.mem_image_of_mem _ hv
  have hv0 : P.v0 ∈ P.S0 := P.mem_S0_of_sum_eq.2 (Or.inl rfl)
  have hwild : ∀ w : HeightOneSpectrum (𝓞 D.host.E), ∃ θ : (w.adicCompletion D.host.E)ˣ →* ℂˣ,
      w.under (𝓞 D.host.F) ∈ S1 D → ∃ p : ℕ, p.Prime ∧ (p : 𝓞 D.host.F) ∈ (w.under (𝓞 D.host.F)).asIdeal ∧
        (∀ x, θ x ^ p = 1) ∧
        (∀ x, IsUnitAt w x → Valued.v ((x : w.adicCompletion D.host.E) - 1) ≤ WithZero.exp (-2 : ℤ) → θ x = 1) ∧
        ∃ k : D.host.Eˣ, IsUnitAt w (atFin w k) ∧
          Valued.v (((atFin w k : (w.adicCompletion D.host.E)ˣ) : w.adicCompletion D.host.E) - 1) ≤
            WithZero.exp (-1 : ℤ) ∧ θ (atFin w k) ≠ 1 := fun w => by
    by_cases hw : w.under (𝓞 D.host.F) ∈ S1 D
    · obtain ⟨p, hp, hp'⟩ := exists_prime_of_mem_chiGridBadPlaces hw
      obtain ⟨θ, hθ⟩ := exists_wild w hp ((natCast_mem_under w p).1 hp')
      exact ⟨θ, fun _ => ⟨p, hp, hp', hθ⟩⟩
    · exact ⟨1, fun h => absurd h hw⟩
  choose θ1 hθ1 using hwild
  set w0 := P.w P.v0 with hw0
  have hu0 : w0.under (𝓞 D.host.F) = P.v0 := P.under_w hv0
  obtain ⟨θ0, ht0, hθ0, k0, hk0, hk0'⟩ := exists_tame_par w0 (leastSplitAuxiliaryPrimeThetaChain_spec D).1 (torsion_order_lt_auxiliary_prime D)
    ((natCast_mem_under w0 _).1 (hu0 ▸ P.basePlace_over_qZero)) (embTau D) e (P.W0.erase w0) θ1
  let θ : ∀ w : HeightOneSpectrum (𝓞 D.host.E), (w.adicCompletion D.host.E)ˣ →* ℂˣ := Function.update θ1 w0 θ0
  have e0 : θ w0 = θ0 := Function.update_self _ _ _
  have e1 : ∀ w, w ≠ w0 → θ w = θ1 w := fun w hw => Function.update_of_ne hw _ _
  have hcase : ∀ w ∈ P.W0, w = w0 ∨ (w ≠ w0 ∧ w.under (𝓞 D.host.F) ∈ S1 D) := fun w hw => by
    obtain ⟨v, hv, rfl⟩ := hW w hw
    rcases P.mem_S0_of_sum_eq.1 hv with rfl | h
    · exact Or.inl rfl
    · refine Or.inr ⟨fun hh => h0 ?_, by rwa [P.under_w hv]⟩
      rwa [← hu0, ← hh, P.under_w hv]
  obtain ⟨χ, hu, ht, hi, hunr, hloc⟩ := exists_hecke_level hcm' e P.W0 θ
    (fun w hw => by
      rcases hcase w hw with rfl | ⟨h1, h2⟩
      · rw [e0]; exact GlobalTheory.ModelChar.continuous_of_tameLoc ht0
      · obtain ⟨p, -, -, -, h, -⟩ := hθ1 w h2
        rw [e1 w h1]; exact continuous_of_level h)
    (fun w hw x => by
      rcases hcase w hw with rfl | ⟨h1, h2⟩
      · rw [e0]; exact ht0.1 x
      · obtain ⟨p, hp, -, h, -⟩ := hθ1 w h2
        rw [e1 w h1]
        exact Complex.norm_eq_one_of_pow_eq_one (by rw [← Units.val_pow_eq_pow_val, h, Units.val_one]) hp.ne_zero)
    (fun w hw w' hcj hw' => by
      obtain ⟨v, hv, rfl⟩ := hW w hw
      obtain ⟨v', hv', rfl⟩ := hW w' hw'
      have := (under_eq_iff_conjPl c hcm.rank hcm.ne _ _).2 (Or.inr hcj)
      rw [P.under_w hv, P.under_w hv'] at this
      subst this
      obtain ⟨e, he⟩ := P.w_split v' hv
      exact not_conjPl_self he hc hcj)
    (fun k hk => by
      have ep : ∏ w ∈ P.W0.erase w0, θ w (atFin w k) = ∏ w ∈ P.W0.erase w0, θ1 w (atFin w k) :=
        Finset.prod_congr rfl fun w hw => by rw [e1 w (Finset.ne_of_mem_erase hw)]
      rw [← Finset.mul_prod_erase _ _ (hW' _ hv0), ← hw0, e0, ep]
      exact hθ0 k hk)
  refine ⟨χ, hu, ht, hi, fun Q hQ => hunr Q fun w hw h => hQ ?_, fun Q hQ => ?_, fun Q hQ => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := hW w hw
    rwa [h, P.under_w hv]
  · have hQ0 := P.mem_S0_of_sum_eq.2 (Or.inr hQ)
    have hun := P.under_w hQ0
    obtain ⟨σ, s1, s2, s3, s4, s5⟩ := hloc _ (hW' _ hQ0) Q hun.symm
    obtain ⟨p, hp, hp', t1, t2, k, t3, t4, t5⟩ := hθ1 (P.w (Q.under (𝓞 D.host.F))) (by rwa [hun])
    rw [e1 _ (fun h => h0 (by rwa [← hu0, ← h, hun]))] at s5
    refine ⟨⟨fun x hx hx' => (s5 x hx).2 (t2 _ ((s2 x).2 hx) (by rw [s3]; exact hx')), fun H => t5 ?_⟩, fun x hx => ?_⟩
    · obtain ⟨x, hx⟩ := s1 k
      rw [← hx] at t3 t4 ⊢
      rw [s3] at t4
      exact (s5 x ((s2 x).1 t3)).1 (H x ((s2 x).1 t3) t4)
    · have hco := coprime_card Q hp ((natCast_mem_under Q p).1 (by rwa [hun] at hp'))
      have hm : Nat.card (𝓞 D.host.E ⧸ Q.asIdeal) - 1 ≠ 0 := fun h => by
        rw [h, Nat.coprime_zero_left] at hco
        exact hp.one_lt.ne' hco
      have hxu : IsUnitAt Q x := by
        have := congrArg (fun y : (Q.adicCompletion D.host.E)ˣ => Valued.v (y : Q.adicCompletion D.host.E)) hx
        simp only [Units.val_pow_eq_pow_val, map_pow, Units.val_one, map_one] at this
        exact (pow_eq_one_iff_left hm).1 this
      refine (s5 x hxu).2 ((pow_eq_one_iff_of_coprime hco).1 ⟨?_, t1 _⟩)
      rw [← map_pow, s4 x _ hx, map_one]
  · obtain ⟨σ, s1, s2, s3, -, s5⟩ := hloc w0 (hW' _ hv0) Q (hQ.trans hu0.symm)
    rw [e0] at s5
    refine ⟨fun x hx hx' => (s5 x hx).2 (ht0.2 _ ((s2 x).2 hx) (by rw [s3]; exact hx')), fun H => hk0' ?_⟩
    obtain ⟨x, hx⟩ := s1 k0
    rw [← hx] at hk0 ⊢
    exact (s5 x ((s2 x).1 hk0)).1 (H x ((s2 x).1 hk0))
end GlobalTheory.GridChars
