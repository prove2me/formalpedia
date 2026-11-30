-- Prove2me | solution 1 for GlobalTheory.AdeleRing.bezout_units_idempotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:51:59.44513+00:00
-- url     : https://prove2.me/submissions/64912922-e53c-49d9-a29f-be05c7cff3c9

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_b4.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsTensorFiniteAdeleEquiv
import Definitions.hex_e4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousSymmFinite
import Definitions.hex_61.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleOrderBezout
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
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
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open GlobalTheory GlobalTheory.AdeleRing
namespace GlobalTheory.AdeleRing
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (R : Set (FiniteAdeleRing (𝓞 E) E)), (∀ y, y ∈ R ↔ ∀ P : HeightOneSpectrum (𝓞 E), Valued.v (y P) ≤ 1) →
    (∀ a b : FiniteAdeleRing (𝓞 E) E, ∃ u ∈ R, ∃ v ∈ R, ∃ r ∈ R, ∃ r' ∈ R, a = r * (u * a + v * b) ∧ b = r' * (u * a + v * b)) ∧
    (∀ p ∈ R, ∀ q ∈ R, ∃ s ∈ R, ∃ t ∈ R, ∃ d ∈ R, ∃ d' ∈ R, (s + t * p) * d = 1 ∧ (s * q + t) * d' = 1) ∧
    (∀ c ∈ R, ∃ e ∈ R, ∃ d ∈ R, e * e = e ∧ e * c * d = e ∧ ∀ m ∈ R, ∀ m' ∈ R, m * m' = 1 → ∀ a ∈ R, ∃ d' ∈ R, (m + (1 - e) * c * a) * d' = 1) := by
  intro E _ _ R hR
  classical
  have mk : ∀ f : ∀ P : HeightOneSpectrum (𝓞 E), P.adicCompletion E, (∀ P, Valued.v (f P) ≤ 1) →
      ∃ y ∈ R, ∀ P, y P = f P := by
    intro f hf
    refine ⟨⟨f, Filter.Eventually.of_forall fun P =>
      (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 E) E P).2 (hf P)⟩, (hR _).2 (fun P => hf P), fun P => rfl⟩
  have hmul : ∀ (x y : FiniteAdeleRing (𝓞 E) E) P, (x * y) P = x P * y P := fun _ _ _ => rfl
  have hadd : ∀ (x y : FiniteAdeleRing (𝓞 E) E) P, (x + y) P = x P + y P := fun _ _ _ => rfl
  have hsub : ∀ (x y : FiniteAdeleRing (𝓞 E) E) P, (x - y) P = x P - y P := fun _ _ _ => rfl
  have hone : ∀ P, (1 : FiniteAdeleRing (𝓞 E) E) P = 1 := fun _ => rfl
  have hv0 : ∀ (P : HeightOneSpectrum (𝓞 E)) (x : P.adicCompletion E), Valued.v x = 0 → x = 0 := fun P x h => (Valued.v).zero_iff.1 h
  have hinv : ∀ (P : HeightOneSpectrum (𝓞 E)) (x : P.adicCompletion E), Valued.v x = 1 → Valued.v x⁻¹ ≤ 1 := fun P x h => by
    rw [map_inv₀, h, inv_one]
  have hne : ∀ (P : HeightOneSpectrum (𝓞 E)) (x : P.adicCompletion E), Valued.v x = 1 → x ≠ 0 := fun P x h h0 => by
    rw [h0, map_zero] at h; exact zero_ne_one h
  refine ⟨fun a b => ?_, fun p hp q hq => ?_, fun c hc => ?_⟩
  · obtain ⟨u, hu, hu'⟩ := mk (fun P => if Valued.v (b P) ≤ Valued.v (a P) then 1 else 0)
      (fun P => by split_ifs <;> simp)
    obtain ⟨w, hw, hw'⟩ := mk (fun P => if Valued.v (b P) ≤ Valued.v (a P) then 0 else 1)
      (fun P => by split_ifs <;> simp)
    obtain ⟨r, hr, hr'⟩ := mk (fun P => if Valued.v (b P) ≤ Valued.v (a P) then 1 else a P / b P)
      (fun P => by
        split_ifs with h
        · simp
        · rw [not_le] at h
          rw [map_div₀, div_le_one₀ (lt_of_le_of_lt zero_le' h)]
          exact h.le)
    obtain ⟨r', hr'', hr'''⟩ := mk (fun P => if Valued.v (b P) ≤ Valued.v (a P) then b P / a P else 1)
      (fun P => by
        split_ifs with h
        · by_cases h0 : Valued.v (a P) = 0
          · rw [hv0 P _ h0, div_zero, map_zero]; exact zero_le'
          · rw [map_div₀, div_le_one₀ (lt_of_le_of_ne zero_le' (Ne.symm h0))]
            exact h
        · simp)
    refine ⟨u, hu, w, hw, r, hr, r', hr'', ?_, ?_⟩
    · refine IsDedekindDomain.FiniteAdeleRing.ext E fun P => ?_
      rw [hmul, hadd, hmul, hmul, hu', hw', hr']
      split_ifs with h
      · simp
      · rw [not_le] at h
        have hb : b P ≠ 0 := fun h0 => by rw [h0, map_zero] at h; exact not_lt_zero' h
        rw [zero_mul, one_mul, zero_add, div_mul_cancel₀ _ hb]
    · refine IsDedekindDomain.FiniteAdeleRing.ext E fun P => ?_
      rw [hmul, hadd, hmul, hmul, hu', hw', hr''']
      split_ifs with h
      · by_cases h0 : a P = 0
        · have : Valued.v (b P) = 0 := le_antisymm (by rw [h0, map_zero] at h; exact h) zero_le'
          rw [hv0 P _ this, h0]; simp
        · rw [one_mul, zero_mul, add_zero, div_mul_cancel₀ _ h0]
      · simp
  · have hpP : ∀ P, Valued.v (p P) ≤ 1 := (hR p).1 hp
    have hqP : ∀ P, Valued.v (q P) ≤ 1 := (hR q).1 hq
    let sf : ∀ P : HeightOneSpectrum (𝓞 E), P.adicCompletion E := fun P => if Valued.v (p P) = 1 then 0 else 1
    let tf : ∀ P : HeightOneSpectrum (𝓞 E), P.adicCompletion E := fun P =>
      if Valued.v (p P) = 1 then 1 else if Valued.v (q P) = 1 then 0 else 1
    have h1 : ∀ P, Valued.v (sf P + tf P * p P) = 1 := fun P => by
      simp only [sf, tf]
      split_ifs with h h'
      · simpa using h
      · simp
      · rw [one_mul, Valuation.map_one_add_of_lt]
        exact lt_of_le_of_ne (hpP P) h
    have h2 : ∀ P, Valued.v (sf P * q P + tf P) = 1 := fun P => by
      simp only [sf, tf]
      split_ifs with h h'
      · simp
      · simpa using h'
      · rw [one_mul, add_comm, Valuation.map_one_add_of_lt]
        exact lt_of_le_of_ne (hqP P) h'
    obtain ⟨s, hs, hs'⟩ := mk sf (fun P => by simp only [sf]; split_ifs <;> simp)
    obtain ⟨t, ht, ht'⟩ := mk tf (fun P => by simp only [tf]; split_ifs <;> simp)
    obtain ⟨d, hd, hd'⟩ := mk (fun P => (sf P + tf P * p P)⁻¹) (fun P => hinv P _ (h1 P))
    obtain ⟨d', hd'', hd'''⟩ := mk (fun P => (sf P * q P + tf P)⁻¹) (fun P => hinv P _ (h2 P))
    refine ⟨s, hs, t, ht, d, hd, d', hd'', ?_, ?_⟩
    · refine IsDedekindDomain.FiniteAdeleRing.ext E fun P => ?_
      rw [hmul, hadd, hmul, hs', ht', hd', hone]
      exact mul_inv_cancel₀ (hne P _ (h1 P))
    · refine IsDedekindDomain.FiniteAdeleRing.ext E fun P => ?_
      rw [hmul, hadd, hmul, hs', ht', hd''', hone]
      exact mul_inv_cancel₀ (hne P _ (h2 P))
  · have hcP : ∀ P, Valued.v (c P) ≤ 1 := (hR c).1 hc
    obtain ⟨e, he, he'⟩ := mk (fun P => if Valued.v (c P) = 1 then 1 else 0)
      (fun P => by split_ifs <;> simp)
    obtain ⟨d, hd, hd'⟩ := mk (fun P => if Valued.v (c P) = 1 then (c P)⁻¹ else 0)
      (fun P => by
        split_ifs with h
        · exact hinv P _ h
        · simp)
    refine ⟨e, he, d, hd, ?_, ?_, ?_⟩
    · refine IsDedekindDomain.FiniteAdeleRing.ext E fun P => ?_
      rw [hmul, he']
      split_ifs <;> simp
    · refine IsDedekindDomain.FiniteAdeleRing.ext E fun P => ?_
      rw [hmul, hmul, he', hd']
      split_ifs with h
      · rw [one_mul, mul_inv_cancel₀ (hne P _ h)]
      · simp
    · intro m hm m' hm' hmm a ha
      have hmP : ∀ P, Valued.v (m P) = 1 := fun P => by
        have h1 : Valued.v (m P) * Valued.v (m' P) = 1 := by
          rw [← map_mul, ← hmul, hmm, hone, map_one]
        refine le_antisymm ((hR m).1 hm P) ?_
        calc (1 : _) = Valued.v (m P) * Valued.v (m' P) := h1.symm
          _ ≤ Valued.v (m P) := mul_le_of_le_one_right' ((hR m').1 hm' P)
      have hX : ∀ P, Valued.v (m P + (1 - e P) * c P * a P) = 1 := fun P => by
        rw [he']
        split_ifs with h
        · rw [sub_self, zero_mul, zero_mul, add_zero, hmP P]
        · rw [Valuation.map_add_eq_of_lt_left, hmP P]
          rw [hmP P, sub_zero, one_mul, map_mul]
          calc Valued.v (c P) * Valued.v (a P) ≤ Valued.v (c P) := mul_le_of_le_one_right' ((hR a).1 ha P)
            _ < 1 := lt_of_le_of_ne (hcP P) h
      obtain ⟨d', hd'', hd'''⟩ := mk (fun P => (m P + (1 - e P) * c P * a P)⁻¹) (fun P => hinv P _ (hX P))
      refine ⟨d', hd'', ?_⟩
      refine IsDedekindDomain.FiniteAdeleRing.ext E fun P => ?_
      rw [hmul, hadd, hmul, hmul, hsub, hone, hd''']
      exact mul_inv_cancel₀ (hne P _ (hX P))
end GlobalTheory.AdeleRing
