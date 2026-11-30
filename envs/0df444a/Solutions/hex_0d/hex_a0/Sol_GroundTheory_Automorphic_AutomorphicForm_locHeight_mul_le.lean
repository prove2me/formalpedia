-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.locHeight_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:48:58.892834+00:00
-- url     : https://prove2.me/submissions/7d6646fe-7061-4b50-8c6b-46c9d808ebd5

import Mathlib
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Theorems.hex_8c.hex_4e.Thm_GroundTheory_Automorphic_AutomorphicForm_one_le_locHeight
import Theorems.hex_1f.hex_f1.Thm_GroundTheory_Automorphic_AutomorphicForm_norm_apply_le_locHeight
import Theorems.hex_a0.hex_33.Thm_GroundTheory_Automorphic_AutomorphicForm_norm_inv_apply_le_locHeight
import Theorems.hex_03.hex_83.Thm_GroundTheory_Automorphic_AutomorphicForm_locHeight_le
import Theorems.hex_c4.hex_4f.Thm_GroundTheory_Automorphic_AutomorphicForm_norm_mul_apply_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
variable {E : Type*} [NormedField E] {n : ℕ}
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution (g h : GL (Fin n) E) :
    locHeight (g * h) ≤ max 1 (n : ℝ) * locHeight g * locHeight h := by
  have hg := one_le_locHeight g
  have hh := one_le_locHeight h
  have hn : (1 : ℝ) ≤ max 1 (n : ℝ) := le_max_left _ _
  have h1 : 1 ≤ max 1 (n : ℝ) * locHeight g * locHeight h := by
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul hn hg zero_le_one (le_trans zero_le_one hn)) hh zero_le_one
          (by positivity)
  have key : ∀ (a b : Matrix (Fin n) (Fin n) E) (A B : ℝ), (∀ i j, ‖a i j‖ ≤ A) →
      (∀ i j, ‖b i j‖ ≤ B) → 1 ≤ A → 1 ≤ B → ∀ i j, ‖(a * b) i j‖ ≤ max 1 (n : ℝ) * A * B := by
    intro a b A B hA hB hA1 hB1 i j
    refine le_trans (norm_mul_apply_le a b hA hB (le_trans zero_le_one hA1) i j) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  refine locHeight_le h1 (fun i j => ?_) fun i j => ?_
  · rw [Units.val_mul]
    exact key _ _ _ _ (norm_apply_le_locHeight g) (norm_apply_le_locHeight h) hg hh i j
  · rw [mul_inv_rev, Units.val_mul]
    have := key _ _ _ _ (norm_inv_apply_le_locHeight h) (norm_inv_apply_le_locHeight g) hh hg i j
    rwa [mul_right_comm] at this
end GroundTheory.Automorphic.AutomorphicForm
