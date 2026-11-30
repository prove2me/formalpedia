-- Prove2me | solution 1 for GlobalTheory.Amp.StabHaar.N_ss
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:41:27.244202+00:00
-- url     : https://prove2.me/submissions/2fecc176-ad4f-4a33-b4ac-185ef58ad6a1

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalFormStatement
import Definitions.hex_76.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormalStatement
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_f3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerDilationWeightsDualIsotropicVector
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_ad.Thm_Formalism_QuantumDeterminants_hpkFacts
import Theorems.hex_f6.hex_6e.Thm_Formalism_QuantumDeterminants_nSubgroup
import Theorems.hex_c1.hex_1b.Thm_GlobalTheory_Amp_NCoord_H_es
import Theorems.hex_ec.hex_9c.Thm_GlobalTheory_Amp_NfMid_esI_inj
import Theorems.hex_9c.hex_9c.Thm_GlobalTheory_Amp_Rad_H_ee
import Theorems.hex_0e.hex_1d.Thm_GlobalTheory_Amp_Rad_H_es
import Theorems.hex_4d.hex_45.Thm_GlobalTheory_Amp_Rad_H_ew
import Theorems.hex_f8.hex_9e.Thm_GlobalTheory_Amp_Rad_H_se
import Theorems.hex_47.hex_00.Thm_GlobalTheory_Amp_Rad_H_we
import Theorems.hex_74.hex_0e.Thm_GlobalTheory_Amp_Rad_cases3
import Theorems.hex_2c.hex_24.Thm_GlobalTheory_Amp_Rad_eI_inj
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_Amp_Rad_eI_ne_esI
import Theorems.hex_c4.hex_78.Thm_GlobalTheory_Amp_Rad_esI_inj
import Theorems.hex_a2.hex_0c.Thm_GlobalTheory_Amp_Rad_wI_ne_esI
import Theorems.hex_12.hex_47.Thm_GlobalTheory_Amp_UEmb_eI_inj
import Theorems.hex_0f.hex_68.Thm_GlobalTheory_Amp_UEmb_eI_ne_esI
import Theorems.hex_31.hex_f5.Thm_GlobalTheory_Amp_UEmb_esI_inj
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
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp Filter Topology
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.Amp.StabHaar
variable {k r : ℕ}
private theorem inv_eq_Hpk_mul_conjTranspose_mul_Hpk_of_mem_Nset {n : Mat k r} (hn : n ∈ Nset k r) : n⁻¹ = Hpk k r * nᴴ * Hpk k r := by
  have hu : nᴴ * Hpk k r * n = Hpk k r := hn.1
  have hH : Hpk k r * Hpk k r = 1 := (Formalism.QuantumDeterminants.hpkFacts k r).2.1
  apply Matrix.inv_eq_left_inv
  calc Hpk k r * nᴴ * Hpk k r * n = Hpk k r * (nᴴ * Hpk k r * n) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hu, hH]
private theorem Hpk_eI_apply (b : Fin r) (p : Fin (2 * r + k + 1)) :
    Hpk k r (eI k r b) p = if p = esI k r b then 1 else 0 := by
  refine Rad.cases3 (P := fun p => Hpk k r (eI k r b) p = if p = esI k r b then 1 else 0) ?_ ?_ ?_ p
  · intro a
    rw [Rad.H_ee, if_neg (Rad.eI_ne_esI a b)]
  · intro j
    rw [Rad.H_ew, if_neg (Rad.wI_ne_esI j b)]
  · intro c
    rw [Rad.H_es]
    by_cases h : b = c
    · subst h; simp
    · have h' : esI k r c ≠ esI k r b := fun e => h ((Rad.esI_inj c b).1 e).symm
      rw [if_neg h, if_neg h']
private theorem Hpk_apply_eI (a : Fin r) (q : Fin (2 * r + k + 1)) :
    Hpk k r q (eI k r a) = if q = esI k r a then 1 else 0 := by
  refine Rad.cases3 (P := fun q => Hpk k r q (eI k r a) = if q = esI k r a then 1 else 0) ?_ ?_ ?_ q
  · intro c
    rw [Rad.H_ee, if_neg (Rad.eI_ne_esI c a)]
  · intro j
    rw [Rad.H_we, if_neg (Rad.wI_ne_esI j a)]
  · intro c
    rw [Rad.H_se]
    by_cases h : c = a
    · subst h; simp
    · have h' : esI k r c ≠ esI k r a := fun e => h ((Rad.esI_inj c a).1 e)
      rw [if_neg h, if_neg h']
end GlobalTheory.Amp.StabHaar
end

set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp Filter Topology
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.StabHaar
variable {k r : ℕ}
namespace GlobalTheory.Amp.StabHaar
theorem _root_.solution {n : Mat k r} (hn : n ∈ Nset k r) (a b : Fin r) (hab : a ≤ b) :
    n (esI k r a) (esI k r b) = if a = b then 1 else 0 := by
  have hinv : n⁻¹ ∈ Nset k r := (Formalism.QuantumDeterminants.nSubgroup k r).2.2 n hn
  have h1 := hinv.2.1 a (eI k r b) (by show a.val ≤ b.val; exact Fin.le_iff_val_le_val.mp hab)
  have h2 : n⁻¹ (eI k r b) (eI k r a) = star (n (esI k r a) (esI k r b)) := by
    rw [inv_eq_Hpk_mul_conjTranspose_mul_Hpk_of_mem_Nset hn, Matrix.mul_apply, Finset.sum_eq_single (esI k r a)]
    · rw [Hpk_apply_eI a (esI k r a), if_pos rfl, mul_one, Matrix.mul_apply, Finset.sum_eq_single (esI k r b)]
      · rw [Hpk_eI_apply b (esI k r b), if_pos rfl, one_mul, Matrix.conjTranspose_apply]
      · intro p _ hp
        rw [Hpk_eI_apply b p, if_neg hp, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro q _ hq
      rw [Hpk_apply_eI a q, if_neg hq, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [h2] at h1
  have h3 : eI k r b = eI k r a ↔ a = b := by rw [Rad.eI_inj]; exact eq_comm
  have h4 := congrArg star h1
  rw [star_star] at h4
  rw [h4]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg h, if_neg (fun e => h (h3.1 e)), star_zero]
end GlobalTheory.Amp.StabHaar
