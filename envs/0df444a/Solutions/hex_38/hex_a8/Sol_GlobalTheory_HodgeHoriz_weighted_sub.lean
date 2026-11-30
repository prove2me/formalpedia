-- Prove2me | solution 1 for GlobalTheory.HodgeHoriz.weighted_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:05:49.878397+00:00
-- url     : https://prove2.me/submissions/3391612d-e640-4d8e-ac83-51f58a7d03a8

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_c0.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFrameFlagCurvature
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.HodgeHoriz
namespace GlobalTheory.HodgeHoriz
theorem _root_.solution {p q : ℕ} (x l : Fin p → ℝ) (y m : Fin q → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ j, 0 ≤ y j) (hs : ∑ i, x i = ∑ j, y j) (hl : ∀ i j, m j ≤ l i) :
    0 ≤ ∑ i, l i * x i - ∑ j, m j * y j ∧
      ((∀ i j, m j < l i) → (∃ j, y j ≠ 0) → 0 < ∑ i, l i * x i - ∑ j, m j * y j) := by
  have key : (∑ j, y j) * (∑ i, l i * x i - ∑ j, m j * y j) =
      ∑ i, ∑ j, (l i - m j) * (x i * y j) := by
    rw [mul_sub]
    nth_rewrite 2 [← hs]
    rw [mul_comm, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hterm : ∀ i j, 0 ≤ (l i - m j) * (x i * y j) := fun i j =>
    mul_nonneg (sub_nonneg.2 (hl i j)) (mul_nonneg (hx i) (hy j))
  have hS : 0 ≤ ∑ j, y j := Finset.sum_nonneg fun j _ => hy j
  constructor
  · rcases hS.eq_or_lt with h0 | h0
    · have hy0 : ∀ j, y j = 0 := fun j =>
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hy j).1 h0.symm j (Finset.mem_univ _)
      have hx0 : ∀ i, x i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hx j).1 (hs.trans h0.symm) i
          (Finset.mem_univ _)
      simp [hx0, hy0]
    · refine le_of_mul_le_mul_left ?_ h0
      rw [mul_zero, key]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hterm i j
  · rintro hlt ⟨j, hj⟩
    have hj' : 0 < y j := (hy j).lt_of_ne' hj
    have h0 : 0 < ∑ j, y j := Finset.sum_pos' (fun j _ => hy j) ⟨j, Finset.mem_univ _, hj'⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs.trans_gt h0).ne'
    have hi' : 0 < x i := (hx i).lt_of_ne' hi
    refine (mul_pos_iff_of_pos_left h0).1 ?_
    rw [key]
    refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => hterm i j)
      ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun j _ => hterm i j) ⟨j, Finset.mem_univ _, ?_⟩⟩
    exact mul_pos (sub_pos.2 (hlt i j)) (mul_pos hi' hj')
end GlobalTheory.HodgeHoriz
