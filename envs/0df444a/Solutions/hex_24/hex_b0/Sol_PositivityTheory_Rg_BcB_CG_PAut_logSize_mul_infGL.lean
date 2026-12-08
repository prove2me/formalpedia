-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.PAut.logSize_mul_infGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:46:43.486948+00:00
-- url     : https://prove2.me/submissions/6348ed22-727c-4c3d-a45c-ae373d9fb95a

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_08.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_BridgeSt
import Definitions.hex_65.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CenterActsByScalarOnEigenformsStatement
import Definitions.hex_d3.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactConjugateRationalEntriesBounded
import Definitions.hex_71.hex_26.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PFinInvMulInfGL
import Theorems.hex_13.hex_b9.Thm_PositivityTheory_Rg_BcB_CG_PAut_infinitePart_le
import Theorems.hex_63.hex_f3.Thm_PositivityTheory_Rg_BcB_CG_PAut_cV_mul
import Theorems.hex_80.hex_2b.Thm_PositivityTheory_Rg_BcB_CG_PAut_cV_infGL
import Theorems.hex_eb.hex_37.Thm_PositivityTheory_Rg_BcB_CG_PAut_finP_mul_infGL
import Theorems.hex_b7.hex_db.Thm_PositivityTheory_Rg_BcB_CG_PAut_finP_inv_mul_infGL
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ac.hex_e6.Thm_GlobalTheory_AdelicU_one_le_height
import Theorems.hex_9f.hex_e9.Thm_GlobalTheory_CompanionTheory_GrowthEntries_norm_entry_le_toL
import Theorems.hex_eb.hex_70.Thm_GlobalTheory_CompanionTheory_GrowthEntries_norm_toL_inv_le_height
import Theorems.hex_bc.hex_9f.Thm_GlobalTheory_CompanionTheory_GrowthEntries_norm_toL_le_height
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_67.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LieAlgebraExponentialFamilies_one_le_height
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_45.hex_6d.Thm_GlobalTheory_LeviIso_IsFrame_sum_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_25.hex_2c.Thm_GroundTheory_Automorphic_AutomorphicForm_one_le_height
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH TypeH)
open PositivityTheory.RgBcC.Bridge (along BridgeSt)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.CG.PAut
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace PositivityTheory.Rg.BcB.CG.PAut
theorem _root_.solution (g : GA E a) : ∃ D : ℝ, ∀ y : GL (Fin a) (Cinf E),
    logSize (g * infGL E a y) ≤ D + 4 * Fintype.card (InfinitePlace E) * Real.log (height y) := by
  let M : InfinitePlace E → Fin a → Fin a → ℝ := fun v i k => ‖cV v (g.val i k)‖ + ‖cV v ((g⁻¹).val i k)‖
  have hM0 : ∀ v i k, 0 ≤ M v i k := fun v i k => add_nonneg (norm_nonneg _) (norm_nonneg _)
  let T : ℝ := ∑ v, ∑ i, ∑ k, M v i k
  have hT0 : 0 ≤ T :=
    Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hM0 v i k
  have hrow0 : ∀ v, ∑ i, ∑ k, M v i k ≤ T := fun v =>
    Finset.single_le_sum (f := fun v => ∑ i, ∑ k, M v i k)
      (fun v _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hM0 v i k) (Finset.mem_univ v)
  have hrow : ∀ v i, ∑ k, M v i k ≤ T := fun v i =>
    (Finset.single_le_sum (f := fun i => ∑ k, M v i k) (fun i _ => Finset.sum_nonneg fun k _ => hM0 v i k)
      (Finset.mem_univ i)).trans (hrow0 v)
  have hcol : ∀ v j, ∑ k, M v k j ≤ T := fun v j =>
    (Finset.sum_le_sum fun k _ => Finset.single_le_sum (f := fun j => M v k j) (fun j _ => hM0 v k j)
      (Finset.mem_univ j)).trans (hrow0 v)
  refine ⟨finP g.val + finP (g⁻¹).val + 4 * Fintype.card (InfinitePlace E) * Real.log (1 + T), fun y => ?_⟩
  have h1 : 1 ≤ height y := one_le_height y
  have hB : 1 ≤ (1 + T) * height y := one_le_mul_of_one_le_of_one_le (by linarith) h1
  have hlogB : Real.log ((1 + T) * height y) = Real.log (1 + T) + Real.log (height y) :=
    Real.log_mul (by linarith) (by linarith)
  have e1 : ∀ v i j, ‖cV v ((g * infGL E a y).val i j)‖ ≤ (1 + T) * height y := by
    intro v i j
    rw [Units.val_mul, cV_mul]
    calc ‖∑ k, cV v (g.val i k) * cV v ((infGL E a y).val k j)‖
        ≤ ∑ k, ‖cV v (g.val i k)‖ * ‖cV v ((infGL E a y).val k j)‖ :=
          (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => norm_mul _ _))
      _ ≤ ∑ k, M v i k * height y := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul (le_add_of_nonneg_right (norm_nonneg _)) ?_
            (norm_nonneg _) (hM0 v i k)
          rw [cV_infGL]
          exact (GlobalTheory.CompanionTheory.GrowthEntries.norm_entry_le_toL _ k j v).trans
            (GlobalTheory.CompanionTheory.GrowthEntries.norm_toL_le_height y)
      _ = (∑ k, M v i k) * height y := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 + T) * height y := mul_le_mul_of_nonneg_right (by linarith [hrow v i]) (by linarith)
  have hinv : (g * infGL E a y)⁻¹ = infGL E a y⁻¹ * g⁻¹ := by rw [_root_.mul_inv_rev, map_inv]
  have e2 : ∀ v i j, ‖cV v (((g * infGL E a y)⁻¹).val i j)‖ ≤ (1 + T) * height y := by
    intro v i j
    rw [hinv, Units.val_mul, cV_mul]
    calc ‖∑ k, cV v ((infGL E a y⁻¹).val i k) * cV v ((g⁻¹).val k j)‖
        ≤ ∑ k, ‖cV v ((infGL E a y⁻¹).val i k)‖ * ‖cV v ((g⁻¹).val k j)‖ :=
          (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => norm_mul _ _))
      _ ≤ ∑ k, height y * M v k j := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul ?_ (le_add_of_nonneg_left (norm_nonneg _))
            (norm_nonneg _) (by linarith)
          rw [cV_infGL]
          exact (GlobalTheory.CompanionTheory.GrowthEntries.norm_entry_le_toL _ i k v).trans
            (GlobalTheory.CompanionTheory.GrowthEntries.norm_toL_inv_le_height y)
      _ = height y * ∑ k, M v k j := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 + T) * height y := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (by linarith [hcol v j]) (by linarith)
  have i1 := infinitePart_le _ _ hB e1
  have i2 := infinitePart_le _ _ hB e2
  have f1 := finP_mul_infGL g y
  have f2 := finP_inv_mul_infGL g y
  have hs : logSize (g * infGL E a y) = infP (g * infGL E a y).val + finP (g * infGL E a y).val +
      (infP ((g * infGL E a y)⁻¹).val + finP ((g * infGL E a y)⁻¹).val) := rfl
  rw [hs, f1, f2]
  rw [hlogB] at i1 i2
  nlinarith
end PositivityTheory.Rg.BcB.CG.PAut
