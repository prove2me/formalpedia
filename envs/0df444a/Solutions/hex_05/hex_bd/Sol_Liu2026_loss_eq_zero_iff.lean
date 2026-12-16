-- Prove2me | solution 1 for Liu2026.loss_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T22:29:11.817264+00:00
-- url     : https://prove2.me/submissions/caa49b74-2e09-49d6-be31-b3ea8d77cec4

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib
namespace Liu2026

open Matrix

theorem _root_.solution (m n : ℕ) (A : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ j, (A j).IsHermitian) (Q : Matrix (Fin n) (Fin 2) ℂ) :
    loss A Q = 0 ↔ ∀ j, ScalarOn Q (A j) := by
  have hnsq : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, nsq X = Complex.normSq (X 0 0) +
      Complex.normSq (X 0 1) + Complex.normSq (X 1 0) + Complex.normSq (X 1 1) := by
    intro X
    simp [nsq, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Complex.normSq_apply]
    ring
  unfold loss
  have hnn : ∀ j, 0 ≤ nsq (tl (Qᴴ * A j * Q)) := fun j => by
    rw [hnsq]
    exact add_nonneg (add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)]
  simp only [Finset.mem_univ, true_implies]
  refine forall_congr' fun j => ?_
  unfold ScalarOn
  set M := Qᴴ * A j * Q with hMdef
  have hH : M.IsHermitian := by
    rw [hMdef, Matrix.IsHermitian]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, (hA j).eq,
      Matrix.mul_assoc]
  have hd : ∀ i, (M i i).im = 0 := fun i => by
    have h1 := congrFun (congrFun hH i) i
    rw [Matrix.conjTranspose_apply] at h1
    exact Complex.conj_eq_iff_im.1 h1
  constructor
  · intro h0
    rw [hnsq] at h0
    have hs : ∀ x y, 0 ≤ Complex.normSq ((tl M) x y) := fun x y => Complex.normSq_nonneg _
    have h00 : tl M 0 0 = 0 := Complex.normSq_eq_zero.1 (by linarith [hs 0 0, hs 0 1, hs 1 0, hs 1 1])
    have h01 : tl M 0 1 = 0 := Complex.normSq_eq_zero.1 (by linarith [hs 0 0, hs 0 1, hs 1 0, hs 1 1])
    have h10 : tl M 1 0 = 0 := Complex.normSq_eq_zero.1 (by linarith [hs 0 0, hs 0 1, hs 1 0, hs 1 1])
    have h11 : tl M 1 1 = 0 := Complex.normSq_eq_zero.1 (by linarith [hs 0 0, hs 0 1, hs 1 0, hs 1 1])
    have htl : tl M = 0 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [h00, h01, h10, h11]
    refine ⟨M.trace.re / 2, ?_⟩
    have hc : ((M.trace.re / 2 : ℝ) : ℂ) = M.trace / 2 := by
      apply Complex.ext <;> simp [Matrix.trace_fin_two, hd 0, hd 1]
    rw [hc]
    unfold tl at htl
    exact sub_eq_zero.1 htl
  · rintro ⟨c, hc⟩
    have h1 : tl M = 0 := by
      unfold tl
      rw [hc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
        show ((c:ℂ) * ((2:ℕ):ℂ)) / 2 = c by push_cast; ring, sub_self]
    rw [h1]; simp [nsq]

end Liu2026

