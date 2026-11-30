-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.keyBound_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:04:19.082858+00:00
-- url     : https://prove2.me/submissions/866e1e93-5696-4095-8f59-c307cc92c4f2

import Definitions.hex_e7.hex_53.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsKey
import Definitions.hex_04.hex_58.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_FibreCardinalityOfModuliMap
import Definitions.hex_f8.hex_1d.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsGram
import Theorems.hex_b0.hex_4a.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_meanAbs_entry
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e9.hex_af.Thm_Formalism_HermitianLattices_ExplicitEstimates_mean_count_of_moduli_space
import Theorems.hex_bc.hex_57.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_mem_dualSub
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions NumberField Formalism.MainNotions.flipTwoThree
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (S : HSpace E) (q : ℕ) (ρ B2 : ℝ) (hρ : 0 ≤ ρ) (hB2 : 0 ≤ B2)
    (hS : ShortFrame S q ρ) (hCS : CSAt S) (hC : CoordCount S q ρ B2) :
    KeyBound S q ((S.rank : ℝ) ^ 2 * (Module.finrank ℚ E : ℝ) * Real.log (2 * ρ + 1) + B2) := by
  classical
  obtain ⟨hfin, hcard⟩ := Formalism.HermitianLattices.ExplicitEstimates.mean_count_of_moduli_space E ρ hρ
  obtain ⟨C, hCc, hCm⟩ := hC
  set Z : Finset E := hfin.toFinset.image (fun x : 𝓞 E => (x : E)) with hZ
  have hZc : (Z.card : ℝ) ≤ (2 * ρ + 1) ^ Module.finrank ℚ E := by
    refine le_trans ?_ hcard
    have : Z.card ≤ hfin.toFinset.card := Finset.card_image_le
    rw [← Set.ncard_eq_toFinset_card _ hfin] at this
    exact_mod_cast this
  let G : Finset (Matrix (Fin S.rank) (Fin S.rank) E) := Fintype.piFinset fun _ => Fintype.piFinset fun _ => Z
  have hGc : (G.card : ℝ) ≤ ((2 * ρ + 1) ^ Module.finrank ℚ E) ^ (S.rank * S.rank) := by
    have : G.card = (Z.card ^ S.rank) ^ S.rank := by
      show (Fintype.piFinset fun _ => Fintype.piFinset fun _ => Z : Finset (Fin S.rank → Fin S.rank → E)).card = _
      rw [Fintype.card_piFinset]
      simp [Fintype.card_piFinset, Finset.prod_const]
    rw [this, pow_mul]
    push_cast
    exact pow_le_pow_left₀ (pow_nonneg (by positivity) _) (pow_le_pow_left₀ (by positivity) hZc S.rank) S.rank
  let K := G.biUnion fun g => (C g).image fun c => (g, c)
  refine ⟨K, ?_, fun L hL hq => ?_⟩
  · have hK : (K.card : ℝ) ≤ G.card * Real.exp B2 := by
      have h1 : K.card ≤ ∑ g ∈ G, ((C g).image fun c => (g, c)).card := Finset.card_biUnion_le
      have h3 : K.card ≤ ∑ g ∈ G, (C g).card := h1.trans (Finset.sum_le_sum fun g _ => Finset.card_image_le)
      have h2 : (K.card : ℝ) ≤ ∑ g ∈ G, ((C g).card : ℝ) := by exact_mod_cast h3
      refine le_trans h2 ?_
      refine le_trans (Finset.sum_le_sum fun g _ => hCc g) ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    have hlog : 0 ≤ Real.log (2 * ρ + 1) := Real.log_nonneg (by linarith)
    rcases Nat.eq_zero_or_pos K.card with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
    have hGpos : (0 : ℝ) < G.card := by
      have : (0 : ℝ) < G.card * Real.exp B2 := lt_of_lt_of_le (by exact_mod_cast h0) hK
      exact pos_of_mul_pos_left this (Real.exp_pos _).le
    calc Real.log K.card ≤ Real.log (G.card * Real.exp B2) := Real.log_le_log (by exact_mod_cast h0) hK
      _ = Real.log G.card + B2 := by rw [Real.log_mul hGpos.ne' (Real.exp_pos _).ne', Real.log_exp]
      _ ≤ Real.log (((2 * ρ + 1) ^ Module.finrank ℚ E) ^ (S.rank * S.rank)) + B2 := by
          gcongr
      _ = (S.rank : ℝ) ^ 2 * (Module.finrank ℚ E : ℝ) * Real.log (2 * ρ + 1) + B2 := by
          rw [Real.log_pow, Real.log_pow]; push_cast; ring
  · obtain ⟨b, hbL, hbs⟩ := hS L hL hq
    refine ⟨b, Finset.mem_biUnion.2 ⟨(keyOf S b L).1, ?_, Finset.mem_image.2 ⟨(keyOf S b L).2,
      hCm L b hL hq hbL hbs, rfl⟩⟩⟩
    have key : ∀ i j, (keyOf S b L).1 i j ∈ Z := by
      intro i j
      have hmem := (mem_dualSub S L (b j)).1 (hq.1 _ (hbL j)) (b i) (hbL i)
      obtain ⟨z, hz⟩ := hmem
      have hzm : z ∈ hfin.toFinset := by
        rw [Set.Finite.mem_toFinset]
        show meanAbs (z : E) ≤ ρ
        have : (z : E) = S.hT (b i) (b j) := hz
        rw [this]
        exact meanAbs_entry S hCS (hbs i) (hbs j)
      exact Finset.mem_image.2 ⟨z, hzm, hz⟩
    exact Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j => key i j
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
