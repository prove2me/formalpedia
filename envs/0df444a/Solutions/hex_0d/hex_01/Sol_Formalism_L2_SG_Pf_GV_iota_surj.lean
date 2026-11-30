-- Prove2me | solution 1 for Formalism.L2.SG.Pf.GV.iota_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:47:09.50816+00:00
-- url     : https://prove2.me/submissions/a95f176a-e8c8-474f-9245-92efc5518b3c

import Mathlib
import Definitions.hex_30.hex_36.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstGVol
import Definitions.hex_77.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHLie
import Definitions.hex_34.hex_f0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHGlue
import Definitions.hex_a9.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHDim
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Definitions.hex_7c.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstGVolMt
import Theorems.hex_78.hex_fe.Thm_Formalism_L2_SG_Pf_GV_iota_mul
import Theorems.hex_33.hex_0a.Thm_Formalism_L2_SG_Pf_GV_iota_conjT
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_c8.hex_ad.Thm_Formalism_QuantumDeterminants_hpkFacts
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


section
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
namespace Formalism.L2.SG.Pf.GV
open Formalism.QuantumDeterminants
variable {k r : ℕ}
end Formalism.L2.SG.Pf.GV
namespace Formalism.L2.SG.Pf.GV
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
private lemma hpk_mul_iota_comm (A : Matrix (Fin k) (Fin k) ℂ) :
    Hpk k r * iota (r := r) A = iota (r := r) A * Hpk k r := by
  simp only [iota, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.one_mul, ← Matrix.mul_assoc, hpk_Ew]
  simp only [Matrix.mul_assoc, EwT_hpk]
end Formalism.L2.SG.Pf.GV
namespace Formalism.L2.SG.Pf.GV
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
private lemma Ew_transpose_mul_iota (A : Matrix (Fin k) (Fin k) ℂ) :
    (Ew k r)ᵀ * iota (r := r) A * Ew k r = A := by
  have h := EwT_Ew (k := k) (r := r)
  have h' : ∀ X : Matrix (Fin k) (Fin k) ℂ, (Ew k r)ᵀ * (Ew k r * X) = X := fun X => by
    rw [← Matrix.mul_assoc, h, Matrix.one_mul]
  simp only [iota, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_assoc, h, h', sub_self, zero_add]
end Formalism.L2.SG.Pf.GV
namespace Formalism.L2.SG.Pf.GV
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WeylGroupFacts Formalism.MainNotions.S
variable {k r : ℕ}
end Formalism.L2.SG.Pf.GV
namespace Formalism.L2.SG.Pf.GV
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WeylGroupFacts Formalism.MainNotions.S
variable {k r : ℕ}
end Formalism.L2.SG.Pf.GV
namespace Formalism.L2.SG.Pf.GV
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WeylGroupFacts Formalism.MainNotions.S
variable {k r : ℕ}
end Formalism.L2.SG.Pf.GV
namespace Formalism.L2.SG.Pf.GV
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WeylGroupFacts Formalism.MainNotions.S
variable {k r : ℕ}
end Formalism.L2.SG.Pf.GV
namespace Formalism.L2.SG.Pf.GV
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WeylGroupFacts Formalism.MainNotions.S
variable {k r : ℕ}
end Formalism.L2.SG.Pf.GV
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.GV
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
namespace Formalism.L2.SG.Pf.GV
theorem _root_.solution {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hg : g ∈ UWset k r (wLastV k r)) :
    g = iota (r := r) ((Ew k r)ᵀ * g * Ew k r) ∧
      ((Ew k r)ᵀ * g * Ew k r)ᴴ * ((Ew k r)ᵀ * g * Ew k r) = 1 := by
  obtain ⟨hU, hfix, hw⟩ := hg
  have hU' : gᴴ * Hpk k r * g = Hpk k r := hU
  have hH2 : Hpk k r * Hpk k r = 1 := (hpkFacts k r).2.1
  have hcol : ∀ j : Fin (2 * r + k + 1), (∀ c, j ≠ pW k r c) → ∀ i, g i j = if i = j then 1 else 0 := by
    intro j hj i
    have hv : g *ᵥ bvec j = bvec j := by
      rcases nonW j hj with ⟨a, rfl⟩ | ⟨a, rfl⟩ | rfl
      · exact (hfix a).1
      · exact (hfix a).2
      · exact hw
    have := congrFun hv i
    simpa [bvec, Matrix.mulVec, dotProduct, Pi.single_apply] using this
  have hEEcol : ∀ l d, (Ew k r * (Ew k r)ᵀ) l (pW k r d) = if l = pW k r d then 1 else 0 := by
    intro l d
    rw [Matrix.mul_apply, Finset.sum_eq_single d]
    · rw [Matrix.transpose_apply, Ew_pW, if_pos rfl, mul_one]
      rfl
    · intro b _ hb
      rw [Matrix.transpose_apply, Ew_pW, if_neg (Ne.symm hb), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hgQ : g * (1 - Ew k r * (Ew k r)ᵀ) = 1 - Ew k r * (Ew k r)ᵀ := by
    ext i j
    by_cases hj : ∀ c, j ≠ pW k r c
    · have h0 : ∀ l, (Ew k r * (Ew k r)ᵀ) l j = 0 := fun l => by
        have := EMET_out_col (k := k) (r := r) 1 l j hj
        rwa [Matrix.mul_one] at this
      have hz : (g * (Ew k r * (Ew k r)ᵀ)) i j = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero (fun l _ => by rw [h0, mul_zero])
      simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply]
      rw [hz, h0 i, hcol j hj i, Matrix.one_apply]
    · push_neg at hj
      obtain ⟨d, rfl⟩ := hj
      have hz : (g * (Ew k r * (Ew k r)ᵀ)) i (pW k r d) = g i (pW k r d) := by
        rw [Matrix.mul_apply, Finset.sum_eq_single (pW k r d)]
        · rw [hEEcol, if_pos rfl, mul_one]
        · intro b _ hb
          rw [hEEcol, if_neg hb, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ _) h
      simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply]
      rw [hz, hEEcol, Matrix.one_apply]
      simp only [sub_self]
  have hQ0 : iota (r := r) (0 : Matrix (Fin k) (Fin k) ℂ) = 1 - Ew k r * (Ew k r)ᵀ := by
    simp [iota]
  have hgQ' : g * iota (r := r) (0 : Matrix (Fin k) (Fin k) ℂ) =
      iota (r := r) (0 : Matrix (Fin k) (Fin k) ℂ) := by
    rw [hQ0]
    exact hgQ
  have h1 : gᴴ * iota (r := r) (0 : Matrix (Fin k) (Fin k) ℂ) * Hpk k r =
      iota (r := r) (0 : Matrix (Fin k) (Fin k) ℂ) * Hpk k r := by
    calc gᴴ * iota (r := r) (0 : Matrix (Fin k) (Fin k) ℂ) * Hpk k r
        = gᴴ * (Hpk k r * iota (r := r) (0 : Matrix (Fin k) (Fin k) ℂ)) := by
          rw [Matrix.mul_assoc, hpk_mul_iota_comm]
      _ = gᴴ * Hpk k r * (g * iota (r := r) (0 : Matrix (Fin k) (Fin k) ℂ)) := by
          rw [hgQ', Matrix.mul_assoc]
      _ = Hpk k r * iota (r := r) (0 : Matrix (Fin k) (Fin k) ℂ) := by
          rw [← Matrix.mul_assoc, hU']
      _ = iota (r := r) (0 : Matrix (Fin k) (Fin k) ℂ) * Hpk k r := hpk_mul_iota_comm _
  have h2 : gᴴ * iota (r := r) (0 : Matrix (Fin k) (Fin k) ℂ) =
      iota (r := r) (0 : Matrix (Fin k) (Fin k) ℂ) := by
    have := congrArg (· * Hpk k r) h1
    simpa only [Matrix.mul_assoc, hH2, Matrix.mul_one] using this
  have hQg : iota (r := r) (0 : Matrix (Fin k) (Fin k) ℂ) * g =
      iota (r := r) (0 : Matrix (Fin k) (Fin k) ℂ) := by
    have := congrArg Matrix.conjTranspose h2
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, iota_conjT,
      Matrix.conjTranspose_zero] at this
  rw [hQ0] at hQg
  set P := Ew k r * (Ew k r)ᵀ with hP
  have e1 : g * P = g - 1 + P := by
    rw [Matrix.mul_sub, Matrix.mul_one] at hgQ
    calc g * P = g - (g - g * P) := (sub_sub_cancel _ _).symm
      _ = g - (1 - P) := by rw [hgQ]
      _ = g - 1 + P := by abel
  have e2 : P * g = g - 1 + P := by
    rw [Matrix.sub_mul, Matrix.one_mul] at hQg
    calc P * g = g - (g - P * g) := (sub_sub_cancel _ _).symm
      _ = g - (1 - P) := by rw [hQg]
      _ = g - 1 + P := by abel
  have e3 : P * P = P := by
    rw [hP, Matrix.mul_assoc, ← Matrix.mul_assoc (Ew k r)ᵀ, EwT_Ew, Matrix.one_mul]
  have e4 : P * g * P = g - 1 + P := by
    rw [Matrix.mul_assoc, e1, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, e2, e3]
    abel
  have hgi : g = iota (r := r) ((Ew k r)ᵀ * g * Ew k r) := by
    have e5 : Ew k r * ((Ew k r)ᵀ * g * Ew k r) * (Ew k r)ᵀ = P * g * P := by
      rw [hP]
      simp only [Matrix.mul_assoc]
    show g = 1 - P + Ew k r * ((Ew k r)ᵀ * g * Ew k r) * (Ew k r)ᵀ
    rw [e5, e4]
    abel
  refine ⟨hgi, ?_⟩
  set M := (Ew k r)ᵀ * g * Ew k r with hM
  have hU2 : (iota (r := r) M)ᴴ * Hpk k r * iota (r := r) M = Hpk k r := by
    rw [← hgi]
    exact hU'
  have h3 : iota (r := r) (Mᴴ * M) * Hpk k r = Hpk k r := by
    rw [iota_mul, ← iota_conjT, Matrix.mul_assoc, ← hpk_mul_iota_comm, ← Matrix.mul_assoc, hU2]
  have h4 : iota (r := r) (Mᴴ * M) = 1 := by
    have := congrArg (· * Hpk k r) h3
    simpa only [Matrix.mul_assoc, hH2, Matrix.mul_one] using this
  calc Mᴴ * M = (Ew k r)ᵀ * iota (r := r) (Mᴴ * M) * Ew k r := (Ew_transpose_mul_iota _).symm
    _ = 1 := by rw [h4, Matrix.mul_one, EwT_Ew]
end Formalism.L2.SG.Pf.GV
