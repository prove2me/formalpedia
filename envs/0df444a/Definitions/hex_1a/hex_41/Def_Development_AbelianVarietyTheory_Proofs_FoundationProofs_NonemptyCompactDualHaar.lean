-- Prove2me | Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T01:01:26.110446+00:00
-- url     : https://prove2.me/theorems/1a41c767-a5f0-5024-b984-06b742ab0a6b
-- title:
--   Nonempty Compact Dual Haar
-- statement:
--   Definitions and structural lemmas for Nonempty Compact Dual Haar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NonemptyCompactDualHaar.lean

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_4c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPosFiniteDensityOfAlmostTranslationInvaria
import Definitions.hex_9e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TranslateChartBallDistortion
import Definitions.hex_56.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReImMapSurjective
import Definitions.hex_2b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompactSpaceUpqTZeroRight
import Definitions.hex_7e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpBallUMemNhds
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7f.hex_66.Thm_GlobalTheory_CompactDualOmega_Jpq_mul_self
import Theorems.hex_9e.hex_e2.Thm_GlobalTheory_ExpBallNhds_Jpq_mul_self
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
open Formalism.BasicNotions MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal
noncomputable section
namespace GlobalTheory.CompactDualExists
section Matrices
variable {n : Type} [Fintype n] [DecidableEq n]
@[instance_reducible] def sumNormedAddCommGroup : NormedAddCommGroup (Matrix n n ℂ) :=
  fast_instance% @PiLp.normedAddCommGroupToPi 1 _ _ _ _ (fun _ ↦ PiLp.normedAddCommGroupToPi 1 _)
attribute [local instance] sumNormedAddCommGroup
@[instance_reducible] def sumNormedSpace : NormedSpace ℝ (Matrix n n ℂ) :=
  fast_instance%
  letI := PiLp.seminormedAddCommGroupToPi 1 (fun _ : n ↦ ℂ)
  letI := PiLp.normedSpaceSeminormedAddCommGroupToPi (R := ℝ) 1 (fun _ : n ↦ ℂ)
  PiLp.normedSpaceSeminormedAddCommGroupToPi 1 _
attribute [local instance] sumNormedSpace
end Matrices
theorem exp_neg_mul {n : Type} [Fintype n] [DecidableEq n] (Y : Matrix n n ℂ) :
    NormedSpace.exp (-Y) * NormedSpace.exp Y = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl Y)), neg_add_cancel,
    NormedSpace.exp_zero]
theorem Jpq_mul_self (P Q : ℕ) : Formalism.UG.Jpq P Q * Formalism.UG.Jpq P Q = 1 := by
  simp [Formalism.UG.Jpq, Matrix.fromBlocks_multiply]
theorem exp_mem {P Q : ℕ} (X : lieU P Q) :
    (NormedSpace.exp X.1).conjTranspose * Formalism.UG.Jpq P Q * NormedSpace.exp X.1 =
      Formalism.UG.Jpq P Q := by
  have hJ := Jpq_mul_self P Q
  have hinv : (Formalism.UG.Jpq P Q)⁻¹ = Formalism.UG.Jpq P Q := Matrix.inv_eq_left_inv hJ
  have hu : IsUnit (Formalism.UG.Jpq P Q) := ⟨⟨_, _, hJ, hJ⟩, rfl⟩
  have hX : X.1.conjTranspose * Formalism.UG.Jpq P Q + Formalism.UG.Jpq P Q * X.1 = 0 := X.2
  have hYh : X.1.conjTranspose = Formalism.UG.Jpq P Q * (-X.1) * (Formalism.UG.Jpq P Q)⁻¹ := by
    rw [hinv, Matrix.mul_neg, ← eq_neg_of_add_eq_zero_left hX, Matrix.mul_assoc, hJ,
      Matrix.mul_one]
  rw [← Matrix.exp_conjTranspose, hYh, Matrix.exp_conj _ _ hu, hinv,
    Matrix.mul_assoc (Formalism.UG.Jpq P Q * NormedSpace.exp (-X.1)), hJ, Matrix.mul_one,
    Matrix.mul_assoc, exp_neg_mul, Matrix.mul_one]
def expU {P Q : ℕ} (X : lieU P Q) : UpqT P Q :=
  (⟨⟨NormedSpace.exp X.1, NormedSpace.exp (-X.1), by simpa using exp_neg_mul (-X.1),
    exp_neg_mul X.1⟩, exp_mem X⟩ : Formalism.UG.Upq P Q)
end GlobalTheory.CompactDualExists


