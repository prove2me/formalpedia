-- Prove2me | solution 1 for GlobalTheory.RadicalAlg.exists_algebra_flagN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:21:48.642907+00:00
-- url     : https://prove2.me/submissions/769af738-f5b2-4d55-9c64-667dee4d6acf

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_f2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqSumEqSumSqAddTwoMulSumLt
import Definitions.hex_3a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi
import Theorems.hex_18.hex_14.Thm_GlobalTheory_RadicalAlg_mem_mapsInto
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_RadicalAlg_exists_orthonormal
import Theorems.hex_91.hex_a1.Thm_GlobalTheory_RadicalAlg_finrank_fixed
import Theorems.hex_5f.hex_65.Thm_GlobalTheory_RadicalAlg_mem_perp
import Theorems.hex_6e.hex_74.Thm_GlobalTheory_RadicalAlg_perp_perp
import Theorems.hex_2c.hex_c4.Thm_GlobalTheory_RadicalAlg_negAdj_negAdj
import Theorems.hex_f4.hex_51.Thm_GlobalTheory_RadicalAlg_negAdj_smul
import Theorems.hex_3e.hex_99.Thm_GlobalTheory_RadicalAlg_negAdj_eq_iff
import Theorems.hex_ef.hex_ed.Thm_GlobalTheory_RadicalAlg_negAdj_mapsInto
import Theorems.hex_70.hex_c8.Thm_GlobalTheory_RadicalAlg_mem_lowering
import Theorems.hex_5f.hex_e5.Thm_GlobalTheory_RadicalAlg_mem_fullLowering
import Theorems.hex_5c.hex_d1.Thm_GlobalTheory_RadicalAlg_lowering_mapsInto
import Theorems.hex_54.hex_f2.Thm_GlobalTheory_RadicalAlg_finrank_fullLowering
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.RadicalAlg
namespace GlobalTheory.RadicalAlg
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (a : ℕ) (j : Fin a → ℕ) (W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)), IsIsoFlag ε j W → ∃ (A : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) (E : Fin (dimN n j) → Matrix (Fin n) (Fin n) ℂ), (∀ X ∈ A, ∀ Y ∈ A, X * Y ∈ A) ∧ (∀ i k, ((E i * (E k)ᴴ).trace).re = if i = k then 1 else 0) ∧ (∀ X, (X ∈ A ∧ Formalism.REAL.inG ε X) ↔ X ∈ Submodule.span ℝ (Set.range E)) ∧ flagN ε W = {g | uMat g - 1 ∈ A} := by
  intro n ε a j W h
  let t : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] ((Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) := Matrix.toLin'
  let A := ((lowering ε W).map t.symm.toLinearMap).restrictScalars ℝ
  have hA : ∀ X, X ∈ A ↔ Matrix.toLin' X ∈ lowering ε W := fun X => by
    simp only [A, Submodule.restrictScalars_mem]
    rw [Submodule.mem_map_equiv]; rfl
  let S := (fullLowering ε W).map t.symm.toLinearMap
  have hS : ∀ X, X ∈ S ↔ Matrix.toLin' X ∈ fullLowering ε W := fun X => by
    simp only [S]
    rw [Submodule.mem_map_equiv]; rfl
  have hSd : Module.finrank ℂ S = dimN n j :=
    (LinearEquiv.finrank_map_eq t.symm _).trans (finrank_fullLowering h)
  let P : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) :=
    { carrier := {X | X ∈ S ∧ negAdj ε X = X}
      add_mem' := fun hX hY => ⟨S.add_mem hX.1 hY.1, by rw [map_add, hX.2, hY.2]⟩
      zero_mem' := ⟨S.zero_mem, map_zero _⟩
      smul_mem' := fun c X hX => by
        have e : c • X = (c : ℂ) • X := rfl
        rw [Set.mem_setOf_eq, e]
        exact ⟨S.smul_mem _ hX.1, by rw [negAdj_smul, hX.2]; simp⟩ }
  have hst : ∀ X ∈ S, negAdj ε X ∈ S := by
    intro X hX
    rw [hS, mem_fullLowering, mem_lowering] at hX ⊢
    refine ⟨⟨fun i => ?_, ?_⟩, fun i => negAdj_mapsInto ε (hX.1.1 i)⟩
    · simpa only [perp_perp] using negAdj_mapsInto ε (hX.2 i)
    · simpa only [perp_perp] using negAdj_mapsInto ε hX.1.2
  have hPd : Module.finrank ℝ P = dimN n j :=
    (finrank_fixed (negAdj ε) (negAdj_negAdj ε) (negAdj_smul ε) S hst P fun _ => Iff.rfl).trans hSd
  obtain ⟨E, hE, hPE⟩ := exists_orthonormal P _ hPd
  refine ⟨A, E, ?_, hE, fun X => ?_, ?_⟩
  · intro X hX Y hY
    rw [hA, mem_lowering] at hX hY ⊢
    rw [Matrix.toLin'_mul]
    exact ⟨fun i y hy => lowering_mapsInto h hX.1 _ _ (hY.1 i y hy),
      fun y hy => lowering_mapsInto h hX.1 _ _ (hY.2 y hy)⟩
  · rw [← hPE, ← negAdj_eq_iff]
    change _ ↔ X ∈ S ∧ negAdj ε X = X
    refine and_congr_left fun hX => ?_
    rw [hA, hS, mem_fullLowering]
    refine ⟨fun h1 => ⟨h1, fun i => ?_⟩, fun h1 => h1.1⟩
    rw [← hX]
    exact negAdj_mapsInto ε (((mem_lowering ε W).mp h1).1 i)
  · ext g
    rw [Set.mem_setOf_eq, hA, mem_lowering]
    simp only [flagN, Set.mem_setOf_eq, mem_mapsInto, mem_perp, Matrix.toLin'_apply, sub_mulVec, one_mulVec]
end GlobalTheory.RadicalAlg
