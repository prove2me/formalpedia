-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FourB_contDiffAt_flagPs_0c6d549abc53
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:38:13.252947+00:00
-- url     : https://prove2.me/submissions/fabadd32-8925-4c12-844b-ef94adadf818

import Mathlib
import Definitions.hex_92.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_FlagPsLine
import Definitions.hex_3a.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_FlagPsDeriv
import Theorems.hex_6f.hex_43.Thm_P2M_GroundTheory_Heights__Heights_FourB_det_flag_eval_f8bc5d8ce1ab
import Theorems.hex_e9.hex_63.Thm_P2M_GroundTheory_Heights__Heights_FourB_norm_det_sigTop_d1ab7a11e30b
import Theorems.hex_05.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_FourB_coeff_det_one_add_X_sq_smul_b3e8f8511644
import Theorems.hex_e0.hex_45.Thm_P2M_GroundTheory_Heights__Heights_FourB_contDiff_det_of_entries_20177112827c
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FourB
open Polynomial Matrix
noncomputable section
variable {N : ℕ} (p i : ℕ) (hi : i ≤ N)
namespace GroundTheory.Heights₂.Heights.FourB
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → (LowerPair N → ℂ)} (hg : ContDiff ℝ 2 g) (hg0 : g 0 = 0) :
    ContDiffAt ℝ 2 (fun z => flagPs N p i hi (g z)) 0 := by
  have hent : ∀ a b, ContDiff ℝ 2 fun z =>
      ((1 : Matrix (Fin N) (Fin N) ℂ) + lowerMatrix (g z)) a b := by
    intro a b
    by_cases h : b < a
    · simp only [Matrix.add_apply, lowerMatrix, Matrix.of_apply, h, dif_pos]
      exact contDiff_const.add
        ((by fun_prop : ContDiff ℝ 2 fun f : LowerPair N → ℂ => f ⟨(a, b), h⟩).comp hg)
    · simp only [Matrix.add_apply, lowerMatrix, Matrix.of_apply, h, dif_neg, not_false_eq_true,
        add_zero]
      exact contDiff_const
  have hdet : ContDiff ℝ 2 fun z => ((((1 : Matrix (Fin N) (Fin N) ℂ) + lowerMatrix (g z)).submatrix
      id (Fin.castLE hi)).conjTranspose * signatureForm N p *
      ((1 + lowerMatrix (g z)).submatrix id (Fin.castLE hi))).det := by
    refine contDiff_det_of_entries fun a b => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id]
    refine ContDiff.sum fun c _ => ContDiff.mul (ContDiff.sum fun d _ => ContDiff.mul ?_
      contDiff_const) (hent _ _)
    simpa [Function.comp_def] using Complex.conjCLE.contDiff.comp (hent d (Fin.castLE hi a))
  have h0 : ((((1 : Matrix (Fin N) (Fin N) ℂ) + lowerMatrix (g 0)).submatrix id
      (Fin.castLE hi)).conjTranspose * signatureForm N p *
      ((1 + lowerMatrix (g 0)).submatrix id (Fin.castLE hi))).det ≠ 0 := by
    have h := det_flag_eval p i hi (0 : LowerPair N → ℂ) 0
    rw [zero_smul] at h
    rw [hg0, h, Complex.ofReal_zero, ← coeff_zero_eq_eval_zero,
      (coeff_det_one_add_X_sq_smul _).1, mul_one]
    intro h'
    have := norm_det_sigTop p i hi
    rw [h', norm_zero] at this
    exact zero_ne_one this
  unfold flagPs
  exact (ContDiffAt.norm ℝ hdet.contDiffAt h0).log (norm_ne_zero_iff.mpr h0)
end GroundTheory.Heights₂.Heights.FourB
