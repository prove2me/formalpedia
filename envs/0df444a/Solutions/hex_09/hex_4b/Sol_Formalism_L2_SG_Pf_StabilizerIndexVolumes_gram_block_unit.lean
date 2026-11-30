-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabilizerIndexVolumes.gram_block_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:34:49.249052+00:00
-- url     : https://prove2.me/submissions/8863b4b3-0925-4968-98b8-54555fdc0b6f

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_78.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_GramBlockUnit
import Theorems.hex_02.hex_1a.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_leadMinor_top
import Theorems.hex_e3.hex_77.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_leadMinor_r
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabilizerIndexVolumes
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.SG.Pf.StabilizerIndexVolumes
theorem _root_.solution {r : ℕ} (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (T T' : E) (hTs : star T = T)
    (hT's : star T' = T') (hZ : IsUnit Z.det)
    (hG : Formalism.MainNotions.S.leadMinorE Z (r + 1) * star (Formalism.MainNotions.S.leadMinorE Z (r + 1)) -
      T * T' * (Formalism.MainNotions.S.leadMinorE Z r * star (Formalism.MainNotions.S.leadMinorE Z r)) ≠ 0)
    (Gr : Matrix (Fin (r + 1) ⊕ Fin (r + 1)) (Fin (r + 1) ⊕ Fin (r + 1)) E)
    (h11 : ∀ a b, Gr (Sum.inl a) (Sum.inl b) = if a = Fin.last r ∧ b = Fin.last r then -T else 0)
    (h12 : ∀ a b, Gr (Sum.inl a) (Sum.inr b) = Z a b)
    (h21 : ∀ a b, Gr (Sum.inr a) (Sum.inl b) = star (Z b a))
    (h22 : ∀ a b, Gr (Sum.inr a) (Sum.inr b) = if a = Fin.last r ∧ b = Fin.last r then -T' else 0) :
    IsUnit Gr.det := by
  classical
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  set l := Fin.last r
  set α : Fin (r + 1) → E := fun a => v (Sum.inl a)
  set β : Fin (r + 1) → E := fun b => v (Sum.inr b)
  have hJ : ∀ (c : E) (γ : Fin (r + 1) → E) (a : Fin (r + 1)),
      ∑ b, (if a = l ∧ b = l then c else 0) * γ b = if a = l then c * γ l else 0 := by
    intro c γ a
    by_cases ha : a = l
    · simp [ha]
    · simp [ha]
  have E1 : Z *ᵥ β = Pi.single l (T * α l) := by
    ext a
    have := congrFun hv (Sum.inl a)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, h11, h12, Pi.zero_apply] at this
    rw [hJ] at this
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
    by_cases ha : a = l
    · rw [if_pos ha] at this ⊢; linear_combination this
    · rw [if_neg ha] at this ⊢; linear_combination this
  have E2 : Z.conjTranspose *ᵥ α = Pi.single l (T' * β l) := by
    ext a
    have := congrFun hv (Sum.inr a)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, h21, h22, Pi.zero_apply] at this
    rw [hJ] at this
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.conjTranspose_apply]
    by_cases ha : a = l
    · rw [if_pos ha] at this ⊢; linear_combination this
    · rw [if_neg ha] at this ⊢; linear_combination this
  have hZi : Z⁻¹ * Z = 1 := nonsing_inv_mul _ hZ
  have hZti : IsUnit Z.conjTranspose.det := by
    rw [Matrix.det_conjTranspose]; exact hZ.star
  have Eβ : β = Z⁻¹ *ᵥ Pi.single l (T * α l) := by
    rw [← E1, Matrix.mulVec_mulVec, hZi, Matrix.one_mulVec]
  have Eα : α = (Z.conjTranspose)⁻¹ *ᵥ Pi.single l (T' * β l) := by
    rw [← E2, Matrix.mulVec_mulVec, nonsing_inv_mul _ hZti, Matrix.one_mulVec]
  set ζ := Z⁻¹ l l
  have hβl : β l = ζ * (T * α l) := by
    have := congrFun Eβ l
    rw [this, Matrix.mulVec_single]; simp [ζ]
  have hαl : α l = star ζ * (T' * β l) := by
    have := congrFun Eα l
    rw [this, Matrix.mulVec_single, ← Matrix.conjTranspose_nonsing_inv]; simp [ζ, Matrix.conjTranspose_apply]
  have hD : Z.det ≠ 0 := hZ.ne_zero
  have hζ : ζ * Z.det = Formalism.MainNotions.S.leadMinorE Z r := by
    rw [leadMinor_r, show ζ = Z⁻¹ l l from rfl, Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv',
      smul_eq_mul]
    field_simp
    rfl
  have hαG : α l * (Formalism.MainNotions.S.leadMinorE Z (r + 1) * star (Formalism.MainNotions.S.leadMinorE Z (r + 1)) -
      T * T' * (Formalism.MainNotions.S.leadMinorE Z r * star (Formalism.MainNotions.S.leadMinorE Z r))) = 0 := by
    rw [leadMinor_top, ← hζ, star_mul']
    have h3 : α l = star ζ * T' * ζ * T * α l := by
      calc α l = star ζ * (T' * β l) := hαl
        _ = star ζ * (T' * (ζ * (T * α l))) := by rw [hβl]
        _ = star ζ * T' * ζ * T * α l := by ring
    linear_combination (Z.det * star Z.det) * h3
  have hαl0 : α l = 0 := by
    rcases mul_eq_zero.mp hαG with h | h
    · exact h
    · exact absurd h hG
  have hβ0 : β = 0 := by rw [Eβ, hαl0]; simp
  have hα0 : α = 0 := by rw [Eα, show β l = 0 from by rw [hβ0]; rfl]; simp
  apply hv0
  ext x
  rcases x with a | b
  · exact congrFun hα0 a
  · exact congrFun hβ0 b
end Formalism.L2.SG.Pf.StabilizerIndexVolumes
