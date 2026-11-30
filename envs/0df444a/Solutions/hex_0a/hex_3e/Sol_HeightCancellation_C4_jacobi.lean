-- Prove2me | solution 1 for HeightCancellation.C4.jacobi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:15:58.536438+00:00
-- url     : https://prove2.me/submissions/3dcf757b-7d48-45f4-b7fa-dd07597e1bec

import Definitions.hex_14.hex_72.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_SingSt
import Definitions.hex_6c.hex_ae.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorIJConjTranspose
import Definitions.hex_fb.hex_9c.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_JacobiBlocks
import Theorems.hex_d8.hex_94.Thm_HeightCancellation_C4_jacobi_blocks
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open HeightCancellation HeightCancellation.C4
open Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB SquareStatements.Sing
open scoped ComplexOrder
namespace HeightCancellation.C4
theorem _root_.solution {k l : ℕ} (O : Matrix (Fin (k + l)) (Fin (k + l)) ℂ) (hO : O.det ≠ 0) :
    O.det * ((revDual O).submatrix (Fin.castLE (Nat.le_add_left l k)) (Fin.castLE (Nat.le_add_left l k))).det =
      (O.submatrix (Fin.castLE (Nat.le_add_right k l)) (Fin.castLE (Nat.le_add_right k l))).det := by
  have h : O.submatrix finSumFinEquiv finSumFinEquiv * O⁻¹.submatrix finSumFinEquiv finSumFinEquiv = 1 := by
    rw [submatrix_mul_equiv, mul_nonsing_inv _ hO.isUnit, submatrix_one_equiv]
  have h1 := jacobi_blocks _ _ h
  rw [det_submatrix_equiv_self] at h1
  have e : (revDual O).submatrix (Fin.castLE (Nat.le_add_left l k)) (Fin.castLE (Nat.le_add_left l k)) =
      ((O⁻¹.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₂ᵀ).submatrix Fin.revPerm Fin.revPerm := by
    ext a b
    have r : ∀ a : Fin l, Fin.rev (Fin.castLE (Nat.le_add_left l k) a) = Fin.natAdd k (Fin.rev a) := fun a =>
      Fin.ext (by have := a.2; simp [Fin.rev]; omega)
    simp only [revDual, submatrix_apply, r, ← transpose_nonsing_inv, transpose_apply, toBlocks₂₂, of_apply,
      finSumFinEquiv_apply_right, Fin.revPerm_apply]
  rw [e, det_submatrix_equiv_self, det_transpose, h1]
  rfl
end HeightCancellation.C4
