-- Prove2me | solution 1 for GlobalTheory.KTypeHighest.inK_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:23:01.813347+00:00
-- url     : https://prove2.me/submissions/a80fbc7a-b387-47e7-8139-5c36be725849

import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_39.hex_20.Def_Formalism_RealPlaceAnalysis_StatementU
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_53.hex_32.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactCasimirHighestWeight
import Definitions.hex_50.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_OrbitStepSpace
import Definitions.hex_7e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KTypeGeneratedByHighest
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


section
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open scoped InnerProductSpace ContDiff
noncomputable section
namespace GlobalTheory.KTypeHighest
section OneParam
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
private theorem sign_mul_self' {n : ℕ} (ε : Fin n → Bool) (a : Fin n) :
    (if ε a then (1 : ℂ) else -1) * (if ε a then 1 else -1) = 1 := by
  split <;> norm_num
private theorem sign_eq_neg_of_ne {n : ℕ} (ε : Fin n → Bool) (a b : Fin n) (h : ε a ≠ ε b) :
    (if ε a then (1 : ℂ) else -1) = -(if ε b then 1 else -1) := by
  cases ha : ε a <;> cases hb : ε b <;> simp_all
private theorem sign_eq_of_eq {n : ℕ} (ε : Fin n → Bool) (a b : Fin n) (h : ε a = ε b) :
    (if ε a then (1 : ℂ) else -1) = (if ε b then 1 else -1) := by
  rw [h]
end OneParam
section Alg
variable {n : ℕ} {ε : Fin n → Bool}
variable {W : Type} [AddCommGroup W] [Module ℂ W]
end Alg
section Rep
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {Vs : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ Vs}
end Rep
end GlobalTheory.KTypeHighest
end
end

set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.KTypeHighest
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.KTypeHighest
theorem _root_.solution (X : Matrix (Fin n) (Fin n) ℂ) :
    inK ε X ↔ Xᴴ = -X ∧ ∀ a b, ε a ≠ ε b → X a b = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    have hc : ∀ a b, X a b * (if ε b then (1 : ℂ) else -1) = (if ε a then (1 : ℂ) else -1) * X a b := by
      intro a b
      have := congrFun (congrFun h2 a) b
      simpa [Formalism.REAL.Jm, Matrix.mul_diagonal, Matrix.diagonal_mul] using this
    have hg : ∀ a b, star (X b a) * (if ε b then (1 : ℂ) else -1) +
        (if ε a then (1 : ℂ) else -1) * X a b = 0 := by
      intro a b
      have := congrFun (congrFun h1 a) b
      simpa [Formalism.REAL.Jm, Matrix.mul_diagonal, Matrix.diagonal_mul] using this
    have hz : ∀ a b, ε a ≠ ε b → X a b = 0 := by
      intro a b hab
      have e1 := hc a b
      have e2 := sign_eq_neg_of_ne ε a b hab
      have e3 := sign_mul_self' ε b
      linear_combination ((if ε b then (1 : ℂ) else -1) / 2) * e1 +
        ((if ε b then (1 : ℂ) else -1) * X a b / 2) * e2 - X a b * e3
    refine ⟨?_, hz⟩
    ext a b
    rw [Matrix.conjTranspose_apply, Matrix.neg_apply]
    by_cases hab : ε a = ε b
    · have e1 := hg a b
      have e2 := sign_eq_of_eq ε a b hab
      have e3 := sign_mul_self' ε b
      linear_combination (if ε b then (1 : ℂ) else -1) * e1 -
        ((if ε b then (1 : ℂ) else -1) * X a b) * e2 - (star (X b a) + X a b) * e3
    · rw [hz a b hab, hz b a (Ne.symm hab)]
      simp
  · rintro ⟨hX, hz⟩
    have hcomm : X * Formalism.REAL.Jm ε = Formalism.REAL.Jm ε * X := by
      ext a b
      simp only [Formalism.REAL.Jm, Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hab : ε a = ε b
      · rw [sign_eq_of_eq ε a b hab]; ring
      · rw [hz a b hab]; ring
    refine ⟨?_, hcomm⟩
    show Xᴴ * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * X = 0
    rw [hX, neg_mul, hcomm, neg_add_cancel]
end GlobalTheory.KTypeHighest
