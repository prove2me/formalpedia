-- Prove2me | solution 1 for GlobalTheory.Amp.NCoord.rad_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:47:17.863134+00:00
-- url     : https://prove2.me/submissions/87bb9136-4c78-44c4-bc07-911d4796a599

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_96.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentLeviRadicalCoordsHomeomorph
import Theorems.hex_3b.hex_72.Thm_GlobalTheory_Amp_NCoord_idx_cases
import Theorems.hex_92.hex_81.Thm_GlobalTheory_Amp_NCoord_H_e
import Theorems.hex_c1.hex_1b.Thm_GlobalTheory_Amp_NCoord_H_es
import Theorems.hex_67.hex_54.Thm_GlobalTheory_Amp_NCoord_herm_three
import Theorems.hex_51.hex_8d.Thm_GlobalTheory_Amp_NCoord_herm_col
import Theorems.hex_bd.hex_90.Thm_GlobalTheory_Amp_NCoord_herm_b_star
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_be.hex_87.Thm_Formalism_QuantumDeterminants_GBasic_herm_bvec
import Theorems.hex_0e.hex_1d.Thm_GlobalTheory_Amp_Rad_H_es
import Theorems.hex_02.hex_79.Thm_GlobalTheory_Amp_Rad_H_ss
import Theorems.hex_49.hex_29.Thm_GlobalTheory_Amp_Rad_H_ws
import Theorems.hex_2c.hex_24.Thm_GlobalTheory_Amp_Rad_eI_inj
import Theorems.hex_2e.hex_37.Thm_GlobalTheory_Amp_Rad_esI_ne_eI
import Theorems.hex_ce.hex_b8.Thm_GlobalTheory_Amp_Rad_esI_ne_wI
import Theorems.hex_e3.hex_d2.Thm_GlobalTheory_Amp_Rad_herm_bvec
import Theorems.hex_5c.hex_20.Thm_GlobalTheory_Amp_Rad_pEl_ee
import Theorems.hex_10.hex_c7.Thm_GlobalTheory_Amp_Rad_pEl_es
import Theorems.hex_71.hex_e0.Thm_GlobalTheory_Amp_Rad_pEl_ew
import Theorems.hex_00.hex_a5.Thm_GlobalTheory_Amp_Rad_pEl_se
import Theorems.hex_b4.hex_a3.Thm_GlobalTheory_Amp_Rad_pEl_ss
import Theorems.hex_bf.hex_0d.Thm_GlobalTheory_Amp_Rad_pEl_sw
import Theorems.hex_0a.hex_b0.Thm_GlobalTheory_Amp_Rad_pEl_we
import Theorems.hex_7c.hex_7d.Thm_GlobalTheory_Amp_Rad_pEl_ws
import Theorems.hex_69.hex_1f.Thm_GlobalTheory_Amp_Rad_pEl_ww
import Theorems.hex_9b.hex_cc.Thm_GlobalTheory_Amp_Rad_star_sg
import Theorems.hex_3d.hex_d3.Thm_GlobalTheory_Amp_Rad_wI_inj
import Theorems.hex_c0.hex_d3.Thm_GlobalTheory_Amp_Rad_wI_ne_eI
import Theorems.hex_12.hex_47.Thm_GlobalTheory_Amp_UEmb_eI_inj
import Theorems.hex_80.hex_32.Thm_GlobalTheory_Amp_UEmb_esI_ne_eI
import Theorems.hex_82.hex_9a.Thm_GlobalTheory_Amp_UEmb_idx_cases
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


section
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.Amp.NCoord
variable {k r : ℕ}
private theorem wI_val_flag_measures (j : Fin (k + 1)) : (wI k r j).val = r + j.val := by
  simp [wI]
private theorem esI_val_flag_measures (a : Fin r) : (esI k r a).val = 2 * r + k - a.val := by
  simp [esI]
private theorem herm_Hpk_bvec_eq_mulVec_apply (v : Fin (2 * r + k + 1) → ℂ) (x : Fin (2 * r + k + 1)) :
    herm (Hpk k r) v (bvec x) = (Hpk k r *ᵥ v) x := by
  simp only [herm, bvec, dotProduct, Pi.star_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro l _ hl
    simp [hl]
  · simp
end GlobalTheory.Amp.NCoord
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NCoord
variable {k r : ℕ}
namespace GlobalTheory.Amp.NCoord
theorem _root_.solution {p : Mat k r} (hp : p ∈ Nset k r) (he : ∀ a i, p i (eI k r a) = if i = eI k r a then 1 else 0) :
    (Sof p)ᴴ = -Sof p ∧ p = pEl k r (Bof p) (Sof p) := by
  obtain ⟨hU, -, hmid⟩ := hp
  have hU' : p ∈ GG k r := hU
  have hcolE : ∀ a, (fun l => p l (eI k r a)) = bvec (eI k r a) := by
    intro a; funext l; rw [he]; simp [bvec, Pi.single_apply]
  have hw : ∀ i j : Fin (k + 1), p (wI k r i) (wI k r j) = if i = j then 1 else 0 := by
    intro i j
    rw [hmid _ _ (by rw [wI_val_flag_measures]; omega) (by rw [wI_val_flag_measures]; have := j.2; omega) (by rw [wI_val_flag_measures]; omega)]
    simp only [Rad.wI_inj]
  have hsw : ∀ (a : Fin r) (j : Fin (k + 1)), p (esI k r a) (wI k r j) = 0 := by
    intro a j
    rw [hmid _ _ (by rw [wI_val_flag_measures]; omega) (by rw [wI_val_flag_measures]; have := j.2; omega)
      (by rw [esI_val_flag_measures]; have := a.2; omega), if_neg (Rad.esI_ne_wI _ _)]
  have hss : ∀ a b : Fin r, p (esI k r a) (esI k r b) = if a = b then 1 else 0 := by
    intro a b
    have h := herm_col hU' (eI k r a) (esI k r b)
    rw [hcolE, herm_Hpk_bvec_eq_mulVec_apply, H_e, Rad.H_es] at h
    exact h
  have hst01 : ∀ c a : Fin r, star (if c = a then (1 : ℂ) else 0) = if c = a then 1 else 0 := by
    intro c a; split_ifs <;> simp
  have hmidw : ∀ j : Fin (k + 1), (fun l => p (wI k r l) (wI k r j)) = bvec j := by
    intro j; funext l; rw [hw]; simp [bvec, Pi.single_apply]
  have hew : ∀ (b : Fin r) (j : Fin (k + 1)),
      p (eI k r b) (wI k r j) = -(star (Bof p b j) * Rad.sg k j) := by
    intro b j
    have h := herm_col hU' (wI k r j) (esI k r b)
    rw [herm_three, Rad.H_ws, hmidw, ← herm_b_star, Rad.herm_bvec] at h
    simp only [hss, hsw, star_zero, zero_mul, Finset.sum_const_zero, add_zero, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    have h2 := congrArg star h
    simp only [star_add, star_mul', star_star, Rad.star_sg, star_zero] at h2
    simp only [Bof]
    linear_combination h2
  have hrel : ∀ a b : Fin r, star (p (eI k r b) (esI k r a)) + herm (Hb k) (Bof p b) (Bof p a)
      + p (eI k r a) (esI k r b) = 0 := by
    intro a b
    have h := herm_col hU' (esI k r a) (esI k r b)
    rw [herm_three, Rad.H_ss] at h
    simp only [hss, hst01, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    exact h
  refine ⟨?_, ?_⟩
  · ext a b
    have h := hrel a b
    have hs := herm_b_star (Bof p a) (Bof p b)
    simp only [conjTranspose_apply, Matrix.neg_apply, Sof, star_add, star_div₀, hs]
    have h2 : star (2 : ℂ) = 2 := by simp
    rw [h2]
    linear_combination h
  · ext i j
    rcases idx_cases i with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases idx_cases j with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [he, Rad.pEl_ee]; simp only [Rad.eI_inj]
    · rw [hew, Rad.pEl_ew]
    · rw [Rad.pEl_es]; simp only [Sof]; ring
    · rw [he, Rad.pEl_we, if_neg (Rad.wI_ne_eI _ _)]
    · rw [hw, Rad.pEl_ww]
    · rw [Rad.pEl_ws]; rfl
    · rw [he, Rad.pEl_se, if_neg (Rad.esI_ne_eI _ _)]
    · rw [hsw, Rad.pEl_sw]
    · rw [hss, Rad.pEl_ss]
end GlobalTheory.Amp.NCoord
