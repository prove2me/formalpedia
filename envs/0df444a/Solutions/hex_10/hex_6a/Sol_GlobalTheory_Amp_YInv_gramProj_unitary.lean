-- Prove2me | solution 1 for GlobalTheory.Amp.YInv.gramProj_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:22:40.629462+00:00
-- url     : https://prove2.me/submissions/108b1ce7-2726-4967-85b3-29b0df240d72

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_ee.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselUnipotentMulVecMiddleVec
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
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.Amp.YInv
private theorem inner_unitary_mulVec_eq_inner {n : ℕ} (κ : Matrix (Fin n) (Fin n) ℂ)
    (hκ : κ ∈ Matrix.unitaryGroup (Fin n) ℂ) (a b : Fin n → ℂ) :
    inner ℂ (WithLp.toLp 2 (κ *ᵥ a)) (WithLp.toLp 2 (κ *ᵥ b)) = inner ℂ (WithLp.toLp 2 a) (WithLp.toLp 2 b) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [WithLp.ofLp_toLp]
  rw [Matrix.star_mulVec, dotProduct_comm, ← dotProduct_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.star_eq_conjTranspose, (Matrix.mem_unitaryGroup_iff').1 hκ, Matrix.one_mulVec, dotProduct_comm]
variable {k r : ℕ}
end GlobalTheory.Amp.YInv
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.YInv
namespace GlobalTheory.Amp.YInv
theorem _root_.solution {n r : ℕ} (P Q : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (v : Fin r → Fin n → ℂ)
    (κ : Matrix (Fin n) (Fin n) ℂ) (hκ : κ ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (h : ∀ p : Fin n → ℂ, WithLp.toLp 2 p ∈ Q ↔ WithLp.toLp 2 (κ *ᵥ p) ∈ P) :
    gramProj Q v = gramProj P (fun a => κ *ᵥ v a) := by
  have hu' : κ * star κ = 1 := (Matrix.mem_unitaryGroup_iff).1 hκ
  have hproj : ∀ y : Fin n → ℂ, P.starProjection (WithLp.toLp 2 (κ *ᵥ y)) =
      WithLp.toLp 2 (κ *ᵥ WithLp.ofLp (Q.starProjection (WithLp.toLp 2 y))) := by
    intro y
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact (h _).1 (by simpa using Q.starProjection_apply_mem (WithLp.toLp 2 y))
    · intro w hw
      have hw' : WithLp.toLp 2 (star κ *ᵥ WithLp.ofLp w) ∈ Q := by
        refine (h _).2 ?_
        rw [Matrix.mulVec_mulVec, hu', Matrix.one_mulVec]
        simpa using hw
      have hweq : w = WithLp.toLp 2 (κ *ᵥ (star κ *ᵥ WithLp.ofLp w)) := by
        rw [Matrix.mulVec_mulVec, hu', Matrix.one_mulVec]
      rw [hweq, ← WithLp.toLp_sub, ← Matrix.mulVec_sub, inner_unitary_mulVec_eq_inner κ hκ]
      have hz := Submodule.starProjection_inner_eq_zero (WithLp.toLp 2 y) _ hw'
      simpa [inner_sub_left] using hz
  have hg : Matrix.gram ℂ (fun a => Q.starProjection (WithLp.toLp 2 (v a))) =
      Matrix.gram ℂ (fun a => P.starProjection (WithLp.toLp 2 (κ *ᵥ v a))) := by
    ext i j
    simp only [Matrix.gram_apply]
    rw [hproj, hproj, inner_unitary_mulVec_eq_inner κ hκ]
  unfold gramProj
  rw [hg]
end GlobalTheory.Amp.YInv
