-- Prove2me | solution 1 for SymBreakQGT.lemma_J_22
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:40:22.73631+00:00
-- url     : https://prove2.me/submissions/b747aaf6-85d1-45b5-882a-cc71f39f2537

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

theorem solution {r : ℕ} (nd : Fin r → ℕ) {E H : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (T : MultilinearMap ℂ (fun i : Fin r => EuclideanSpace ℂ (Fin (nd i))) (E →ₗ[ℂ] H)) (CT : ℝ)
    (hT : ∀ (u : ∀ i, EuclideanSpace ℂ (Fin (nd i))) (ξ : E), ‖T u ξ‖ ≤ CT * (∏ i, ‖u i‖) * ‖ξ‖) :
    ∀ ξ : (∀ i, Fin (nd i)) → E,
      ‖∑ α, T (fun i => EuclideanSpace.single (α i) 1) (ξ α)‖ ≤
        CT * Real.sqrt (∏ i, (nd i : ℝ)) * Real.sqrt (∑ α, ‖ξ α‖ ^ 2) := by
  intro ξ
  have h1 : ∀ α : (∀ i, Fin (nd i)),
      ‖T (fun i => EuclideanSpace.single (α i) (1:ℂ)) (ξ α)‖ ≤ CT * ‖ξ α‖ := by
    intro α
    have := hT (fun i => EuclideanSpace.single (α i) (1:ℂ)) (ξ α)
    simpa using this
  have hcard : (∏ i, (nd i : ℝ)) = ((Finset.univ : Finset (∀ i, Fin (nd i))).card : ℝ) := by
    simp [Fintype.card_pi]
  have hcs : (∑ α, ‖ξ α‖) ≤ Real.sqrt (∏ i, (nd i : ℝ)) * Real.sqrt (∑ α, ‖ξ α‖ ^ 2) := by
    have := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (∀ i, Fin (nd i)))
      (fun _ => (1:ℝ)) (fun α => ‖ξ α‖)
    rw [hcard]
    have e1 : (∑ α : (∀ i, Fin (nd i)), (1:ℝ) * ‖ξ α‖) = ∑ α, ‖ξ α‖ :=
      Finset.sum_congr rfl (fun _ _ => one_mul _)
    have e2 : (∑ α : (∀ i, Fin (nd i)), (1:ℝ) ^ 2) = ((Finset.univ : Finset (∀ i, Fin (nd i))).card : ℝ) := by
      rw [Finset.sum_congr rfl (fun _ _ => one_pow 2), Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [e1, e2] at this
    exact this
  by_cases hC : 0 ≤ CT
  · calc ‖∑ α, T (fun i => EuclideanSpace.single (α i) 1) (ξ α)‖
        ≤ ∑ α, ‖T (fun i => EuclideanSpace.single (α i) (1:ℂ)) (ξ α)‖ := norm_sum_le _ _
      _ ≤ ∑ α, CT * ‖ξ α‖ := Finset.sum_le_sum (fun α _ => h1 α)
      _ = CT * ∑ α, ‖ξ α‖ := by rw [Finset.mul_sum]
      _ ≤ CT * (Real.sqrt (∏ i, (nd i : ℝ)) * Real.sqrt (∑ α, ‖ξ α‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs hC
      _ = _ := by ring
  · rw [not_le] at hC
    have hz : ∀ α, ξ α = 0 := by
      intro α
      by_contra hne
      have hpos : 0 < ‖ξ α‖ := norm_pos_iff.mpr hne
      have := h1 α
      have h2 : CT * ‖ξ α‖ < 0 := mul_neg_of_neg_of_pos hC hpos
      linarith [norm_nonneg (T (fun i => EuclideanSpace.single (α i) (1:ℂ)) (ξ α))]
    simp [hz]
