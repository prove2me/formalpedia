-- Prove2me | solution 1 for NAGFlow.AFB.eq_120
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:41:51.117579+00:00
-- url     : https://prove2.me/submissions/d3a5489f-f9ba-44ef-9901-6ab052fc660a

import Mathlib
import Definitions.hex_e4.hex_4f.Def_NAGFlow_AFB_Setting

open NAGFlow.AFB

theorem solution {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (h : V → ℝ) (gradh : V → V) (g : V → ℝ) (D Q : Set V) (μ L : ℝ)
    (hprob : IsAFBProblem h gradh g D Q μ L)
    (α γ : ℕ → ℝ) (x y w v : ℕ → V) (hrun : IsAFBRun gradh g D Q μ L α γ x y w v)
    (k : ℕ) (p : V) (hp : IsSubgrad g D (v (k + 1)) p)
    (hVI : ∀ z ∈ Q, 0 ≤ inner ℝ (gradh (y k) + ((γ k + μ * α k) / α k) • (v (k + 1) - w k) + p)
      (z - v (k + 1))) :
    ∀ z ∈ Q, γ k * inner ℝ (v (k + 1) - v k) (v (k + 1) - z) ≤
      μ * α k * inner ℝ (y k - v (k + 1)) (v (k + 1) - z) -
        α k * inner ℝ (gradh (y k) + p) (v (k + 1) - z) := by
  have ha := hrun.alpha_pos k
  have hg : 0 < γ k := by
    have hprod : 0 < γ k * (1 + α k) := by
      rw [← hrun.step_rel k]
      exact mul_pos hprob.h_class.L_pos (pow_pos ha 2)
    exact pos_of_mul_pos_left hprod (by positivity)
  have hd : 0 < γ k + μ * α k :=
    add_pos_of_pos_of_nonneg hg (mul_nonneg hprob.h_class.mu_nonneg ha.le)
  have hw : (γ k + μ * α k) • w k = γ k • v k + (μ * α k) • y k := by
    rw [hrun.w_eq k, smul_smul, one_div, mul_inv_cancel₀ hd.ne', one_smul]
  have he : α k • (gradh (y k) + ((γ k + μ * α k) / α k) • (v (k + 1) - w k) + p) =
      α k • (gradh (y k) + p) + γ k • (v (k + 1) - v k) -
        (μ * α k) • (y k - v (k + 1)) := by
    rw [smul_add, smul_add, smul_smul, mul_comm (α k), div_mul_cancel₀ _ ha.ne',
      smul_sub, hw, add_smul, smul_add, smul_sub, smul_sub]
    abel
  intro z hz
  have hi := mul_nonneg ha.le (hVI z hz)
  rw [← real_inner_smul_left, he, ← neg_sub (v (k + 1)) z, inner_neg_right,
    inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left] at hi
  linarith only [hi]
