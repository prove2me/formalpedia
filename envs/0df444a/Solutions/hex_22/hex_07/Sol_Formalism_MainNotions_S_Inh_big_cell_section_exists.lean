-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.big_cell_section_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:41:23.008165+00:00
-- url     : https://prove2.me/submissions/cfc68d2a-022e-4b34-a0b6-a22ba0b76fc1

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Theorems.hex_43.hex_38.Thm_Formalism_MainNotions_S_Inh_big_cell_section_properties
import Theorems.hex_4b.hex_db.Thm_Formalism_MainNotions_S_Inh_frame_gives_unitary_block
import Theorems.hex_60.hex_08.Thm_Formalism_MainNotions_S_Inh_hermitian_form_unitary_invariant
import Theorems.hex_e1.hex_d4.Thm_Formalism_MainNotions_S_Inh_signature_form_inverse_facts
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Matrix MeasureTheory
open scoped ContDiff
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (k0 r : ℕ) (z z' : Vec k0 r) (hT : 0 < Tz (k0 + 1) r z) (hT' : 0 < Tz (k0 + 1) r z')
    (hf : ∃ g, Formalism.MainNotions.S.IsFrameW (k0 + 1) r z g) (hf' : ∃ g, Formalism.MainNotions.S.IsFrameW (k0 + 1) r z' g) :
    ∃ μsec, IsSection (k0 + 1) r z z' μsec := by
  obtain ⟨g, hg⟩ := hf
  obtain ⟨g', hg'⟩ := hf'
  obtain ⟨A, hA, hzA⟩ := frame_gives_unitary_block z g hg
  obtain ⟨B, hB, hzB⟩ := frame_gives_unitary_block z' g' hg'
  obtain ⟨hCB, hC⟩ := signature_form_inverse_facts B hB
  obtain ⟨hsm, hun⟩ := big_cell_section_properties k0
  set T := Tz (k0 + 1) r z with hTdef
  set T' := Tz (k0 + 1) r z' with hTdef'
  set C := Hb (k0 + 1) * Bᴴ * Hb (k0 + 1) with hCdef
  have hc0 : 0 < Real.sqrt T * Real.sqrt T' := mul_pos (Real.sqrt_pos.2 hT) (Real.sqrt_pos.2 hT')
  have hcc : (Real.sqrt T * Real.sqrt T') * (Real.sqrt T * Real.sqrt T') = T * T' := by
    calc _ = (Real.sqrt T * Real.sqrt T) * (Real.sqrt T' * Real.sqrt T') := by ring
      _ = T * T' := by rw [Real.mul_self_sqrt hT.le, Real.mul_self_sqrt hT'.le]
  have hdom : ∀ ζ : ℂ, T * T' < Complex.normSq ζ →
      1 < Complex.normSq (ζ * (((Real.sqrt T * Real.sqrt T' : ℝ) : ℂ))⁻¹) := by
    intro ζ hζ
    rw [Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_ofReal, hcc, ← div_eq_mul_inv, lt_div_iff₀ (mul_pos hT hT')]
    linarith
  refine ⟨fun ζ => A * bigCellSectionMatrix k0 (ζ * (((Real.sqrt T * Real.sqrt T' : ℝ) : ℂ))⁻¹) * C, ?_, ?_⟩
  · intro i j
    simp only [Matrix.mul_apply, Finset.sum_mul]
    refine ContDiffOn.sum fun b _ => ContDiffOn.sum fun a _ => ?_
    refine (contDiffOn_const.mul ?_).mul contDiffOn_const
    exact (hsm a b).comp (contDiff_id.mul contDiff_const).contDiffOn (fun ζ hζ => hdom ζ hζ)
  · intro ζ hζ
    obtain ⟨hM, hv⟩ := hun _ (hdom ζ hζ)
    set M := bigCellSectionMatrix k0 (ζ * (((Real.sqrt T * Real.sqrt T' : ℝ) : ℂ))⁻¹) with hMdef
    constructor
    · calc (A * M * C)ᴴ * Hb (k0 + 1) * (A * M * C) = Cᴴ * (Mᴴ * (Aᴴ * Hb (k0 + 1) * A) * M) * C := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = Hb (k0 + 1) := by rw [hA, hM, hC]
    · rw [hzA, hzB, Matrix.mulVec_mulVec]
      have e1 : A * M * C * B = A * M := by rw [Matrix.mul_assoc, hCB, Matrix.mul_one]
      rw [e1, ← Matrix.mulVec_mulVec, hermitian_form_unitary_invariant _ A hA, Matrix.mulVec_smul]
      have e2 : ∀ (s t : ℝ) (x y : Fin (k0 + 1 + 1) → ℂ), herm (Hb (k0 + 1)) ((s : ℂ) • x) ((t : ℂ) • y) =
          ((t * s : ℝ) : ℂ) * herm (Hb (k0 + 1)) x y := by
        intro s t x y
        simp [herm, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, star_smul]
        ring
      rw [e2, hv]
      have hne : (((Real.sqrt T * Real.sqrt T' : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast hc0.ne'
      field_simp
end Formalism.MainNotions.S.Inh
