-- Prove2me | solution 1 for GlobalTheory.RationalCount.count_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:12:28.598767+00:00
-- url     : https://prove2.me/submissions/b1cfd326-fb3d-4ac8-a5c5-7715bc8eec0c

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_db.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LamXEquivariant
import Definitions.hex_38.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NearTrivialPointwise
import Definitions.hex_93.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FgOfHtNeZero
import Definitions.hex_d7.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PackingGeometricMeanSeparated
import Definitions.hex_a1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPointStatement
import Definitions.hex_38.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TruncatedLeastLatticeSizePos
import Theorems.hex_90.hex_93.Thm_GlobalTheory_RationalCount_finrank_op
import Theorems.hex_62.hex_77.Thm_GlobalTheory_RationalCount_card_places
import Theorems.hex_3b.hex_a5.Thm_GlobalTheory_RationalCount_truncatedLeastLatticeSize_pos
import Theorems.hex_0a.hex_b2.Thm_GlobalTheory_RationalCount_separated
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4b.hex_ca.Thm_GlobalTheory_Count_FrameMajorant_card_places
import Theorems.hex_3a.hex_c4.Thm_GlobalTheory_packing_geometric_mean_separated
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
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.RationalCount
variable (I : AutInst)
namespace GlobalTheory.RationalCount
theorem _root_.solution (I : AutInst) (x y : I.GA) (r : InfinitePlace I.F → ℝ) (hn : 1 ≤ I.n) (_hr : ∀ v, 0 ≤ r v) :
    {a : I.GA | a ∈ I.GFset ∧ (x⁻¹ * a * y).2 ∈ I.Kset ∧ ∀ v, dOp (uMat ((x⁻¹ * a * y).1 v)) ≤ r v}.Finite ∧
    (({a : I.GA | a ∈ I.GFset ∧ (x⁻¹ * a * y).2 ∈ I.Kset ∧
        ∀ v, dOp (uMat ((x⁻¹ * a * y).1 v)) ≤ r v}.ncard : ℕ) : ℝ) ≤
      (1 + 2 * Real.sqrt I.n * Real.exp ((∑ v, r v) / I.f) / (tau1 I x * tau1 I y)) ^ (2 * (I.n ^ 2 * I.f)) := by
  set A := {a : I.GA | a ∈ I.GFset ∧ (x⁻¹ * a * y).2 ∈ I.Kset ∧ ∀ v, dOp (uMat ((x⁻¹ * a * y).1 v)) ≤ r v}
  let s : I.GA → InfinitePlace I.F → (EuclideanSpace ℂ (Fin I.n) →L[ℂ] EuclideanSpace ℂ (Fin I.n)) :=
    fun a v => op (uMat ((x⁻¹ * a * y).1 v))
  have hla : 0 < tau1 I x * tau1 I y := mul_pos (truncatedLeastLatticeSize_pos I hn x) (truncatedLeastLatticeSize_pos I hn y)
  have hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → tau1 I x * tau1 I y ≤
      (∏ v, ‖s a v - s b v‖) ^ ((1 : ℝ) / Fintype.card (InfinitePlace I.F)) :=
    fun a ha b hb hab => separated I hn x y a b ha.1 hb.1 ha.2.1 hb.2.1 hab
  have hcard : (0 : ℝ) < Fintype.card (InfinitePlace I.F) := by exact_mod_cast Fintype.card_pos
  have hinj : Set.InjOn s A := by
    intro a ha b hb h
    by_contra hab
    have := hsep a ha b hb hab
    rw [h] at this
    simp only [sub_self, norm_zero, Finset.prod_const, Finset.card_univ] at this
    rw [zero_pow Fintype.card_ne_zero, Real.zero_rpow (one_div_pos.2 hcard).ne'] at this
    exact absurd this (not_le.2 hla)
  have : FiniteDimensional ℝ (EuclideanSpace ℂ (Fin I.n) →L[ℂ] EuclideanSpace ℂ (Fin I.n)) :=
    Module.Finite.trans ℂ _
  obtain ⟨hfin, hle⟩ := GlobalTheory.packing_geometric_mean_separated (InfinitePlace I.F)
    (fun _ => EuclideanSpace ℂ (Fin I.n) →L[ℂ] EuclideanSpace ℂ (Fin I.n)) (2 * I.n ^ 2)
    (by nlinarith) (fun _ => finrank_op I.n) (tau1 I x * tau1 I y) (s '' A) (fun v => Real.exp (r v)) hla
    (fun v => Real.exp_pos _) (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      exact hsep a ha b hb fun h => hab (by rw [h]))
  have hA : {t ∈ s '' A | ∀ v, ‖t v‖ ≤ Real.exp (r v)} = s '' A := by
    refine Set.sep_eq_self_iff_mem_true.2 ?_
    rintro _ ⟨a, ha, rfl⟩ v
    exact (Real.le_exp_log _).trans (Real.exp_le_exp.2 (ha.2.2 v))
  rw [hA] at hfin hle
  refine ⟨hfin.of_finite_image hinj, ?_⟩
  rw [hinj.ncard_image, ← Real.exp_sum, ← Real.exp_mul, card_places, mul_one_div, mul_assoc 2 (I.n ^ 2)] at hle
  refine hle.trans (pow_le_pow_left₀ (by positivity) ?_ _)
  have h1 : (1 : ℝ) ≤ Real.sqrt I.n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have h2 := Real.exp_pos ((∑ v, r v) / I.f)
  gcongr
  linarith
end GlobalTheory.RationalCount
