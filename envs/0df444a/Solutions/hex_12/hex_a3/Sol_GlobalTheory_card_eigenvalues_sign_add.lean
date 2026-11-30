-- Prove2me | solution 1 for GlobalTheory.card_eigenvalues_sign_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T17:11:16.488996+00:00
-- url     : https://prove2.me/submissions/15b05a23-dc5f-43a9-b120-d8647b8ddba4

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
import Theorems.hex_93.hex_fb.Thm_GlobalTheory_posDef_submatrix_diagonal_add
import Theorems.hex_44.hex_08.Thm_GlobalTheory_posDef_neg_submatrix_diagonal_add
import Theorems.hex_67.hex_a9.Thm_GlobalTheory_card_le_card_pos_of_posDef
import Theorems.hex_b0.hex_2a.Thm_GlobalTheory_submatrix_eq_eigenvalues

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open GlobalTheory
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
namespace GlobalTheory
theorem _root_.solution {j : n → ℂ} (hj : ∀ k, j k = 1 ∨ j k = -1)
    {E : Matrix n n ℂ} (hE : ‖E‖ < 1) (hH : (diagonal j + E).IsHermitian) :
    (Finset.univ.filter fun k => 0 < hH.eigenvalues k).card =
        (Finset.univ.filter fun k => j k = 1).card ∧
      (Finset.univ.filter fun k => hH.eigenvalues k < 0).card =
        (Finset.univ.filter fun k => j k = -1).card := by
  have hJ : (diagonal j).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint _ (by
      ext k
      rcases hj k with h | h <;> simp [h])
  have hEH : E.IsHermitian := by simpa using hH.sub hJ
  have hp : (Finset.univ.filter fun k => j k = 1).card ≤
      (Finset.univ.filter fun k => 0 < hH.eigenvalues k).card := by
    obtain ⟨Q, hQ⟩ := submatrix_eq_eigenvalues hH (Subtype.val : {k // j k = 1} → n)
    have h := posDef_submatrix_diagonal_add hEH hE
      (Subtype.val_injective (p := fun k => j k = 1)) fun a => a.2
    rw [hQ] at h
    simpa [Fintype.card_subtype] using card_le_card_pos_of_posDef _ Q h
  have hq : (Finset.univ.filter fun k => j k = -1).card ≤
      (Finset.univ.filter fun k => hH.eigenvalues k < 0).card := by
    obtain ⟨Q, hQ⟩ := submatrix_eq_eigenvalues hH (Subtype.val : {k // j k = -1} → n)
    have h := posDef_neg_submatrix_diagonal_add hEH hE
      (Subtype.val_injective (p := fun k => j k = -1)) fun a => a.2
    rw [hQ, ← Matrix.neg_mul, ← Matrix.mul_neg, diagonal_neg] at h
    have h' := card_le_card_pos_of_posDef (fun k => -hH.eigenvalues k) Q (by simpa using h)
    simpa [Fintype.card_subtype] using h'
  have h1 : (Finset.univ.filter fun k => 0 < hH.eigenvalues k).card +
      (Finset.univ.filter fun k => hH.eigenvalues k < 0).card ≤ Fintype.card n := by
    rw [← Finset.card_union_of_disjoint]
    · exact Finset.card_le_univ _
    · exact Finset.disjoint_filter.2 fun k _ h => h.le.not_gt
  have h2 : Fintype.card n ≤ (Finset.univ.filter fun k => j k = 1).card +
      (Finset.univ.filter fun k => j k = -1).card := by
    refine le_trans (Finset.card_le_card fun k _ => ?_) (Finset.card_union_le _ _)
    simpa using hj k
  omega
end GlobalTheory
