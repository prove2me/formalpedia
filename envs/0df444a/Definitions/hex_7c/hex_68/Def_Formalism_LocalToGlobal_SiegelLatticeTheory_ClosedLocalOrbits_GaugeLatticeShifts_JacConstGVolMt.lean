-- Prove2me | Definitions.hex_7c.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstGVolMt
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstGVolMt
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-30T15:32:48.15664+00:00
-- url     : https://prove2.me/theorems/7c68864d-bc3d-5953-9b22-8418f794425f
-- title:
--   Jac Const GVol Mt
-- statement:
--   Definitions and structural lemmas for Jac Const GVol Mt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstGVolMt.lean

import Mathlib
import Definitions.hex_30.hex_36.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstGVol
import Definitions.hex_77.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHLie
import Definitions.hex_34.hex_f0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHGlue
import Definitions.hex_a9.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHDim
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Theorems.hex_1a.hex_8d.Thm_Formalism_FourierDecayAlt_P_B2x3_mulVec_bvec
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_c7.hex_aa.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_left
import Theorems.hex_b4.hex_e9.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_right
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7b.hex_3d.Thm_Formalism_HN_DualPolygon_cE_apply
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_67.hex_64.Thm_Formalism_L2_SG_Pf_BH_Sw_RL_sq
import Theorems.hex_c8.hex_7a.Thm_Formalism_L2_SG_Pf_BH_Sw_mulVec_bvec
import Theorems.hex_0a.hex_28.Thm_Formalism_L2_SG_Pf_BH_adj_of_lie
import Theorems.hex_12.hex_3b.Thm_Formalism_L2_SG_Pf_BH_col_zero
import Theorems.hex_79.hex_9d.Thm_Formalism_L2_SG_Pf_BH_exp_mem_UH
import Theorems.hex_ab.hex_2e.Thm_Formalism_L2_SG_Pf_BH_exp_mulVec_of_zero
import Theorems.hex_47.hex_7f.Thm_Formalism_L2_SG_Pf_GV_RLk_injective
import Theorems.hex_de.hex_aa.Thm_Formalism_L2_SG_Pf_GV_RLk_sq
import Theorems.hex_53.hex_ee.Thm_Formalism_L2_SG_Pf_GV_gLie_eq
import Theorems.hex_36.hex_2a.Thm_Formalism_MainNotions_BridgeCSB_RL_injective
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_24.hex_17.Thm_Formalism_QuantumDeterminants_BruhatBigCell_mulVec_bvec
import Theorems.hex_c8.hex_ad.Thm_Formalism_QuantumDeterminants_hpkFacts
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6
import Theorems.hex_ad.hex_5e.Thm_P2M_Formalism_QuantumDeterminants_BruhatBigCell_hpk_mul_apply__884182e8d623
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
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
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
namespace Formalism.L2.SG.Pf.GV
open Formalism.QuantumDeterminants
variable {k r : ℕ}
def pW (k r : ℕ) (c : Fin k) : Fin (2 * r + k + 1) := ⟨r + c.val, by omega⟩
theorem pW_inj : Function.Injective (pW k r) := fun a b h => by
  apply Fin.ext
  have := congrArg Fin.val h
  simp only [pW, Fin.val_mk] at this
  omega
def Ew (k r : ℕ) : Matrix (Fin (2 * r + k + 1)) (Fin k) ℂ := fun i c => if i = pW k r c then 1 else 0
theorem EwT_Ew : (Ew k r)ᵀ * Ew k r = 1 := by
  ext c d
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Ew, Matrix.one_apply]
  rw [Finset.sum_eq_single (pW k r c)]
  · simp [pW_inj.eq_iff]
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ _) h
theorem Ew_conjT : (Ew k r)ᴴ = (Ew k r)ᵀ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, Ew]
  split_ifs <;> simp
def iota (A : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ :=
  1 - Ew k r * (Ew k r)ᵀ + Ew k r * A * (Ew k r)ᵀ
end Formalism.L2.SG.Pf.GV
namespace Formalism.L2.SG.Pf.GV
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
theorem tau_pW (c : Fin k) : tau k r (pW k r c) = pW k r c := by
  have := c.isLt
  have hv : (pW k r c).val = r + c.val := rfl
  apply Fin.ext
  show (if (pW k r c).val < r ∨ r + k < (pW k r c).val then 2 * r + k - (pW k r c).val
    else (pW k r c).val) = (pW k r c).val
  rw [if_neg (by rw [hv]; omega)]
theorem sgn_pW (c : Fin k) : sgn k r (pW k r c) = 1 := by
  have := c.isLt
  have hv : (pW k r c).val = r + c.val := rfl
  show (if (pW k r c).val = r + k then (-1 : ℂ) else 1) = 1
  rw [if_neg (by rw [hv]; omega)]
lemma hpk_apply_of_outer_index (i j : Fin (2 * r + k + 1)) :
    Hpk k r i j = if j = tau k r i then sgn k r i else 0 := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [Hpk, tau, sgn, Fin.ext_iff, Fin.val_mk]
  split_ifs <;> first | rfl | omega | norm_num
theorem hpk_mul_apply' {X : Type*} (A : Matrix (Fin (2 * r + k + 1)) X ℂ) (i : Fin (2 * r + k + 1)) (j : X) :
    (Hpk k r * A) i j = sgn k r i * A (tau k r i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (tau k r i)]
  · rw [hpk_apply_of_outer_index, if_pos rfl]
  · intro b _ hb
    rw [hpk_apply_of_outer_index, if_neg hb, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h
theorem hpk_Ew : Hpk k r * Ew k r = Ew k r := by
  ext i c
  rw [hpk_mul_apply']
  have hi := i.isLt
  have hc := c.isLt
  simp only [Ew, sgn, tau, pW, Fin.ext_iff, Fin.val_mk]
  split_ifs <;> first | rfl | omega | (simp; done) | norm_num
theorem EwT_hpk : (Ew k r)ᵀ * Hpk k r = (Ew k r)ᵀ := by
  have h := congrArg Matrix.conjTranspose (hpk_Ew (k := k) (r := r))
  rw [Matrix.conjTranspose_mul, (hpkFacts k r).1, Ew_conjT] at h
  exact h
theorem EwT_bvec (j : Fin (2 * r + k + 1)) (hj : ∀ c, j ≠ pW k r c) : (Ew k r)ᵀ *ᵥ bvec j = 0 := by
  ext c
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Ew, bvec, Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro i _
  split_ifs with h
  · subst h
    rw [Pi.single_apply, if_neg (hj c).symm, mul_zero]
  · rw [zero_mul]
def wLastV (k r : ℕ) : Fin (2 * r + k + 1) → ℂ := bvec (wI k r (Fin.last k))
end Formalism.L2.SG.Pf.GV
namespace Formalism.L2.SG.Pf.GV
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
theorem Ew_pW (c b : Fin k) : Ew k r (pW k r c) b = if c = b then 1 else 0 := by
  simp only [Ew, pW_inj.eq_iff]
theorem wEmbeddingConj_apply_wPositions (M : Matrix (Fin k) (Fin k) ℂ) (c d : Fin k) :
    (Ew k r * M * (Ew k r)ᵀ) (pW k r c) (pW k r d) = M c d := by
  simp [Matrix.mul_apply, Ew_pW]
theorem EMET_out_row (M : Matrix (Fin k) (Fin k) ℂ) (i j : Fin (2 * r + k + 1)) (hi : ∀ c, i ≠ pW k r c) :
    (Ew k r * M * (Ew k r)ᵀ) i j = 0 := by
  have h0 : ∀ x, Ew k r i x = 0 := fun x => if_neg (hi x)
  simp [Matrix.mul_apply, h0]
theorem EMET_out_col (M : Matrix (Fin k) (Fin k) ℂ) (i j : Fin (2 * r + k + 1)) (hj : ∀ c, j ≠ pW k r c) :
    (Ew k r * M * (Ew k r)ᵀ) i j = 0 := by
  have h0 : ∀ x, Ew k r j x = 0 := fun x => if_neg (hj x)
  simp [Matrix.mul_apply, Matrix.transpose_apply, h0]
theorem nonW (i : Fin (2 * r + k + 1)) (hi : ∀ c, i ≠ pW k r c) :
    (∃ a : Fin r, i = eI k r a) ∨ (∃ a : Fin r, i = esI k r a) ∨ i = wI k r (Fin.last k) := by
  have hl := i.isLt
  by_cases h1 : i.val < r
  · left
    exact ⟨⟨i.val, h1⟩, Fin.ext (by simp only [eI, Fin.val_mk])⟩
  · by_cases h2 : r + k < i.val
    · right; left
      refine ⟨⟨2 * r + k - i.val, by omega⟩, Fin.ext ?_⟩
      simp only [esI, Fin.val_mk]
      omega
    · by_cases h3 : i.val = r + k
      · right; right
        exact Fin.ext (by simp only [wI, Fin.val_mk, Fin.val_last]; omega)
      · exfalso
        exact hi ⟨i.val - r, by omega⟩ (Fin.ext (by simp only [pW, Fin.val_mk]; omega))
theorem tau_nonW (i : Fin (2 * r + k + 1)) (hi : ∀ c, i ≠ pW k r c) : ∀ c, tau k r i ≠ pW k r c := by
  intro c h
  have hc := c.isLt
  have hl := i.isLt
  have hv := congrArg Fin.val h
  simp only [tau, pW, Fin.val_mk] at hv
  split_ifs at hv with h1
  · omega
  · exact hi c (Fin.ext (by simp only [pW, Fin.val_mk]; omega))
end Formalism.L2.SG.Pf.GV
namespace Formalism.L2.SG.Pf.GV
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WeylGroupFacts Formalism.MainNotions.S
variable {k r : ℕ}
def cE (k r : ℕ) : Matrix (Fin k) (Fin k) ℂ →ₗ[ℝ] Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ where
  toFun Y := Ew k r * Y * (Ew k r)ᵀ
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    rw [RingHom.id_apply, ← Complex.coe_smul, ← Complex.coe_smul, Matrix.mul_smul, Matrix.smul_mul]
theorem cE_apply (Y : Matrix (Fin k) (Fin k) ℂ) : cE k r Y = Ew k r * Y * (Ew k r)ᵀ := rfl
theorem sum_eq_sum_wPositions (f : Fin (2 * r + k + 1) → ℝ) (hf : ∀ i, (∀ c, i ≠ pW k r c) → f i = 0) :
    ∑ i, f i = ∑ c, f (pW k r c) := by
  symm
  rw [show (∑ c, f (pW k r c)) = ∑ i ∈ Finset.univ.map ⟨pW k r, pW_inj⟩, f i from
    (Finset.sum_map Finset.univ ⟨pW k r, pW_inj⟩ f).symm]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  apply hf
  intro c hc
  exact hi (Finset.mem_map.mpr ⟨c, Finset.mem_univ _, hc.symm⟩)
theorem norm_cE (Y : Matrix (Fin k) (Fin k) ℂ) : ‖Formalism.MainNotions.BridgeCSB.RL (cE k r Y)‖ = ‖RLk Y‖ := by
  have h1 := Formalism.L2.SG.Pf.BH.Sw.RL_sq (k := k) (r := r) (cE k r Y)
  have h2 := RLk_sq Y
  have key : ∑ i, ∑ j, ‖(cE k r Y) i j‖ ^ 2 = ∑ c, ∑ d, ‖Y c d‖ ^ 2 := by
    rw [sum_eq_sum_wPositions (fun i => ∑ j, ‖(cE k r Y) i j‖ ^ 2) (fun i hi => Finset.sum_eq_zero (fun j _ => by
      rw [cE_apply, EMET_out_row _ _ _ hi, norm_zero]; ring))]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [sum_eq_sum_wPositions (fun j => ‖(cE k r Y) (pW k r c) j‖ ^ 2) (fun j hj => by
      rw [cE_apply, EMET_out_col _ _ _ hj, norm_zero]; ring)]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [cE_apply, wEmbeddingConj_apply_wPositions]
  have h3 : ‖Formalism.MainNotions.BridgeCSB.RL (cE k r Y)‖ ^ 2 = ‖RLk Y‖ ^ 2 := by
    rw [h1, h2, key]
  rw [← Real.sqrt_sq (norm_nonneg (Formalism.MainNotions.BridgeCSB.RL (cE k r Y))),
    ← Real.sqrt_sq (norm_nonneg (RLk Y)), h3]
theorem EwT_conjT : ((Ew k r)ᵀ)ᴴ = Ew k r := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, Ew]
  split_ifs <;> simp
theorem cE_conjT (Y : Matrix (Fin k) (Fin k) ℂ) : (cE k r Y)ᴴ = cE k r Yᴴ := by
  rw [cE_apply, cE_apply]
  simp only [Matrix.conjTranspose_mul, Ew_conjT, EwT_conjT, Matrix.mul_assoc]
theorem adjH_cE' (Y : Matrix (Fin k) (Fin k) ℂ) : Formalism.MainNotions.BridgeCSB.adjH (cE k r Y) = cE k r Yᴴ := by
  show Hpk k r * (cE k r Y)ᴴ * Hpk k r = cE k r Yᴴ
  rw [cE_conjT, cE_apply]
  simp only [← Matrix.mul_assoc, hpk_Ew]
  simp only [Matrix.mul_assoc, EwT_hpk]
theorem adjH_cE {Y : Matrix (Fin k) (Fin k) ℂ} (hY : Yᴴ = -Y) :
    Hpk k r * (cE k r Y)ᴴ * Hpk k r + cE k r Y = 0 := by
  have h := adjH_cE' (k := k) (r := r) Y
  show Formalism.MainNotions.BridgeCSB.adjH (cE k r Y) + cE k r Y = 0
  rw [h, hY, map_neg, neg_add_cancel]
theorem lieOf_S : lieOf (UWset k r (wLastV k r)) = cE k r '' (skewH k : Set (Matrix (Fin k) (Fin k) ℂ)) := by
  ext X
  constructor
  · intro hX
    have hadj := Formalism.L2.SG.Pf.BH.adj_of_lie fun t => (hX t).1
    have hadj' : Formalism.MainNotions.BridgeCSB.adjH X = -X := eq_neg_of_add_eq_zero_left hadj
    have hkill : ∀ j, (∀ c, j ≠ pW k r c) → X *ᵥ bvec j = 0 := by
      intro j hj
      rcases nonW j hj with ⟨a, rfl⟩ | ⟨a, rfl⟩ | rfl
      · exact Formalism.L2.SG.Pf.BH.col_zero _ fun t => ((hX t).2.1 a).1
      · exact Formalism.L2.SG.Pf.BH.col_zero _ fun t => ((hX t).2.1 a).2
      · exact Formalism.L2.SG.Pf.BH.col_zero _ fun t => (hX t).2.2
    have hcol : ∀ i j, (∀ c, j ≠ pW k r c) → X i j = 0 := by
      intro i j hj
      have := congrFun (hkill j hj) i
      rwa [Formalism.L2.SG.Pf.BH.Sw.mulVec_bvec] at this
    have hrow : ∀ i j, (∀ c, i ≠ pW k r c) → X i j = 0 := by
      intro i j hi
      have e : X i j = -Formalism.MainNotions.BridgeCSB.adjH X i j := by rw [hadj', Matrix.neg_apply, neg_neg]
      rw [e, Formalism.MainNotions.BridgeCSB.adjH_apply, hcol _ _ (tau_nonW i hi), star_zero]; simp
    set Y := (Ew k r)ᵀ * X * Ew k r with hY
    have hYe : ∀ c d, Y c d = X (pW k r c) (pW k r d) := by
      intro c d
      rw [hY, Matrix.mul_apply, Finset.sum_eq_single (pW k r d)]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (pW k r c)]
        · rw [Matrix.transpose_apply, Ew_pW, if_pos rfl, one_mul, Ew_pW, if_pos rfl, mul_one]
        · intro b _ hb; rw [Matrix.transpose_apply, Ew, if_neg hb, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _ hb; rw [Ew, if_neg hb, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hXY : cE k r Y = X := by
      ext i j
      rw [cE_apply]
      by_cases hi : ∃ c, i = pW k r c
      · obtain ⟨c, rfl⟩ := hi
        by_cases hj : ∃ d, j = pW k r d
        · obtain ⟨d, rfl⟩ := hj
          rw [wEmbeddingConj_apply_wPositions, hYe]
        · push_neg at hj
          rw [EMET_out_col _ _ _ hj, hcol _ _ hj]
      · push_neg at hi
        rw [EMET_out_row _ _ _ hi, hrow _ _ hi]
    refine ⟨Y, ?_, hXY⟩
    show Yᴴ = -Y
    ext c d
    rw [Matrix.conjTranspose_apply, Matrix.neg_apply, hYe, hYe]
    have := congrFun (congrFun hadj' (pW k r c)) (pW k r d)
    rw [Formalism.MainNotions.BridgeCSB.adjH_apply, tau_pW, tau_pW, sgn_pW, sgn_pW, one_mul, mul_one, Matrix.neg_apply] at this
    exact this
  · rintro ⟨Y, hY, rfl⟩ t
    have hsk : ((t : ℂ) • Y)ᴴ = -((t : ℂ) • Y) := by
      have hY' : Yᴴ = -Y := hY
      rw [Matrix.conjTranspose_smul, hY', Complex.star_def, Complex.conj_ofReal, smul_neg]
    have hX : (t : ℂ) • cE k r Y = cE k r ((t : ℂ) • Y) := by
      rw [cE_apply, cE_apply, Matrix.mul_smul, Matrix.smul_mul]
    rw [hX]
    refine ⟨Formalism.L2.SG.Pf.BH.exp_mem_UH (adjH_cE hsk) 1 |> fun h => by simpa using h, fun a => ⟨?_, ?_⟩, ?_⟩
    · exact Formalism.L2.SG.Pf.BH.exp_mulVec_of_zero _ _ (by rw [cE_apply, ← Matrix.mulVec_mulVec,
        EwT_bvec _ (fun c h => by have := congrArg Fin.val h; simp [eI, pW] at this; omega), Matrix.mulVec_zero])
    · exact Formalism.L2.SG.Pf.BH.exp_mulVec_of_zero _ _ (by rw [cE_apply, ← Matrix.mulVec_mulVec,
        EwT_bvec _ (fun c h => by have := congrArg Fin.val h; simp [esI, pW] at this; have := a.isLt; have := c.isLt; omega),
        Matrix.mulVec_zero])
    · exact Formalism.L2.SG.Pf.BH.exp_mulVec_of_zero _ _ (by rw [cE_apply, ← Matrix.mulVec_mulVec, wLastV,
        EwT_bvec _ (fun c h => by have := congrArg Fin.val h; simp [wI, pW] at this; have := c.isLt; omega),
        Matrix.mulVec_zero])
theorem lieE_S : lieE (UWset k r (wLastV k r)) = (skewH k).map (Formalism.MainNotions.BridgeCSB.RL ∘ₗ cE k r) := by
  have hspan : lieE (UWset k r (wLastV k r)) =
      Submodule.span ℝ ((Formalism.MainNotions.BridgeCSB.RL ∘ₗ cE k r) '' (skewH k : Set (Matrix (Fin k) (Fin k) ℂ))) := by
    unfold lieE
    rw [lieOf_S, Set.image_image]
    rfl
  rw [hspan, Submodule.span_image, Submodule.span_eq]
end Formalism.L2.SG.Pf.GV
namespace Formalism.L2.SG.Pf.GV
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WeylGroupFacts Formalism.MainNotions.S
variable {k r : ℕ}
end Formalism.L2.SG.Pf.GV
namespace Formalism.L2.SG.Pf.GV
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WeylGroupFacts Formalism.MainNotions.S
variable {k r : ℕ}
def phi (k r : ℕ) (g : ↥(Formalism.REAL.UJ (εT k))) : Mt k r :=
  (iota (r := r) (uMat g) : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)
end Formalism.L2.SG.Pf.GV
namespace Formalism.L2.SG.Pf.GV
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WeylGroupFacts Formalism.MainNotions.S
variable {k r : ℕ}
abbrev SW (k r : ℕ) : Set (Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) := UWset k r (wLastV k r)
theorem cE_inj : Function.Injective (cE k r) := by
  intro X Y h
  have h0 := EwT_Ew (k := k) (r := r)
  have key : ∀ Z : Matrix (Fin k) (Fin k) ℂ, (Ew k r)ᵀ * cE k r Z * Ew k r = Z := fun Z => by
    rw [cE_apply]
    simp only [Matrix.mul_assoc, h0, Matrix.mul_one]
    rw [← Matrix.mul_assoc, h0, Matrix.one_mul]
  rw [← key X, h, key]
def eqG (k : ℕ) : ↥(skewH k) ≃ₗ[ℝ] ↥(Gauge.gLie (εT k)) :=
  (Submodule.equivMapOfInjective _ RLk_injective (skewH k)).trans (LinearEquiv.ofEq _ _ gLie_eq.symm)
def eqS (k r : ℕ) : ↥(skewH k) ≃ₗ[ℝ] ↥(lieE (SW k r)) :=
  (Submodule.equivMapOfInjective (Formalism.MainNotions.BridgeCSB.RL ∘ₗ cE k r)
    (Formalism.MainNotions.BridgeCSB.RL_injective.comp cE_inj) (skewH k)).trans (LinearEquiv.ofEq _ _ lieE_S.symm)
theorem eqG_apply (Y : ↥(skewH k)) : ((eqG k Y : ↥(Gauge.gLie (εT k))) : EuclideanSpace ℝ (Fin k × Fin k × Bool)) =
    RLk (Y : Matrix (Fin k) (Fin k) ℂ) := rfl
theorem eqS_apply (Y : ↥(skewH k)) :
    ((eqS k r Y : ↥(lieE (SW k r))) : EuclideanSpace ℝ (Fin (2 * r + k + 1) × Fin (2 * r + k + 1) × Bool)) =
    Formalism.MainNotions.BridgeCSB.RL (cE k r (Y : Matrix (Fin k) (Fin k) ℂ)) := rfl
def isoT (k r : ℕ) : ↥(Gauge.gLie (εT k)) ≃ₗᵢ[ℝ] ↥(lieE (SW k r)) :=
  { (eqG k).symm.trans (eqS k r) with
    norm_map' := fun y => by
      obtain ⟨Y, rfl⟩ := (eqG k).surjective y
      show ‖(eqS k r ((eqG k).symm (eqG k Y)))‖ = ‖eqG k Y‖
      rw [LinearEquiv.symm_apply_apply]
      show ‖((eqS k r Y : ↥(lieE (SW k r))) : EuclideanSpace ℝ (Fin (2 * r + k + 1) × Fin (2 * r + k + 1) × Bool))‖ =
        ‖((eqG k Y : ↥(Gauge.gLie (εT k))) : EuclideanSpace ℝ (Fin k × Fin k × Bool))‖
      rw [eqS_apply, eqG_apply, norm_cE] }
end Formalism.L2.SG.Pf.GV
namespace Formalism.L2.SG.Pf.GV
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WeylGroupFacts Formalism.MainNotions.S
variable {k r : ℕ}
def nu0 (k r : ℕ) : Measure (Mt k r) := (Gauge.muGauge (εT k)).map (phi k r)
instance (k : ℕ) : (Gauge.muGauge (εT k)).IsMulLeftInvariant := by
  unfold Gauge.muGauge; infer_instance
instance (k : ℕ) : IsFiniteMeasure (Gauge.muGauge (εT k)) := by
  unfold Gauge.muGauge
  exact ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
end Formalism.L2.SG.Pf.GV


