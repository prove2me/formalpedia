-- Prove2me | solution 1 for GlobalTheory.Mean4.wallSet_floor_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:46:56.020917+00:00
-- url     : https://prove2.me/submissions/f122c8df-b0bd-4e7a-bf6c-1a450cc5c10b

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_74.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointsDenseInWall
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4
namespace GlobalTheory.Mean4
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (j : ℕ) (τ₀ : ι) (hN : 0 < N) (m : ℕ)
    (hm : 0 < m) (u : ι → Fin N → ℝ) (hu : u ∈ wallSet (N := N) j τ₀ (1 / (4 * (N : ℝ)))) :
    (fun τ i => ((⌊(4 * (N : ℝ) * m) * u τ i⌋ : ℤ) : ℝ) / (4 * (N : ℝ) * m)) ∈
      wallSet (N := N) j τ₀ (1 / (4 * (N : ℝ))) := by
  obtain ⟨h1, h2, h3⟩ := hu
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hM : (0 : ℝ) < 4 * (N : ℝ) * m := by positivity
  refine ⟨fun τ i => ?_, fun a b hab hb => ?_, fun τ a b hab hb => ?_⟩
  · have h := abs_le.mp (h1 τ i)
    have hup : ((⌊(4 * (N : ℝ) * m) * u τ i⌋ : ℤ) : ℝ) ≤ (4 * (N : ℝ) * m) * u τ i := Int.floor_le _
    have hlo : -(2 * (N : ℤ) * m) ≤ ⌊(4 * (N : ℝ) * m) * u τ i⌋ := by
      rw [Int.le_floor]
      push_cast
      nlinarith [h.1]
    have hlo' : -(2 * (N : ℝ) * m) ≤ ((⌊(4 * (N : ℝ) * m) * u τ i⌋ : ℤ) : ℝ) := by exact_mod_cast hlo
    rw [abs_le]
    constructor
    · rw [le_div_iff₀ hM]; linarith
    · rw [div_le_iff₀ hM]; nlinarith [h.2]
  · simp only [h2 a b hab hb]
  · have h := h3 τ a b hab hb
    have hk : (4 * (N : ℝ) * m) * u τ b + m ≤ (4 * (N : ℝ) * m) * u τ a := by
      have := mul_le_mul_of_nonneg_left h hM.le
      have e : (4 * (N : ℝ) * m) * (1 / (4 * (N : ℝ))) = m := by field_simp
      rw [e] at this
      linarith
    have hf := Int.floor_le_floor hk
    rw [Int.floor_add_natCast] at hf
    have hf' : ((⌊(4 * (N : ℝ) * m) * u τ b⌋ : ℤ) : ℝ) + m ≤ ((⌊(4 * (N : ℝ) * m) * u τ a⌋ : ℤ) : ℝ) := by
      exact_mod_cast hf
    show 1 / (4 * (N : ℝ)) ≤ _
    rw [← sub_div, le_div_iff₀ hM]
    have e : (1 / (4 * (N : ℝ))) * (4 * (N : ℝ) * m) = m := by field_simp
    rw [e]
    linarith
end GlobalTheory.Mean4
