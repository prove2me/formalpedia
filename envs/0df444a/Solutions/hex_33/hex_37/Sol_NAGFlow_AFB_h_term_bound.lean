-- Prove2me | solution 1 for NAGFlow.AFB.h_term_bound
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:31:26.964969+00:00
-- url     : https://prove2.me/submissions/6d69dcc7-bc25-4659-a35f-82a83b95c85c

import Mathlib
import Definitions.hex_e4.hex_4f.Def_NAGFlow_AFB_Setting

open NAGFlow.AFB

private lemma segment_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {h : V → ℝ} {gradh : V → V} {μ L : ℝ} {Q : Set V}
    (hc : Convex ℝ Q) (hs : IsS11On h gradh μ L Q) {x y : V} (hx : x ∈ Q) (hy : y ∈ Q) :
    h x - h y - inner ℝ (gradh y) (x - y) ≤ L / 2 * ‖x - y‖ ^ 2 := by
  let d := x - y
  let z (t : ℝ) := y + t • d
  have hz : Set.MapsTo z (Set.Icc (0 : ℝ) 1) Q :=
    fun _ ht => hc.add_smul_sub_mem hy hx ht
  let C := L / 2 * ‖d‖ ^ 2
  let F (t : ℝ) := h (z t) - t * t * C
  let F' (t : ℝ) := inner ℝ (gradh (z t)) d - (t + t) * C
  have hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt F (F' t) (Set.Icc 0 1) t := by
    intro t ht
    have ht' := hasDerivAt_id' t
    have dz : HasDerivAt z d t := by
      simpa only [one_smul] using (ht'.smul_const d).const_add y
    have dh : HasDerivWithinAt (h ∘ z) (inner ℝ (gradh (z t)) d) (Set.Icc 0 1) t :=
      (hs.hasGrad _ (hz ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t
        dz.hasDerivWithinAt hz
    have dq : HasDerivAt (fun s : ℝ => s * s * C) ((t + t) * C) t := by
      simpa only [Pi.mul_apply, one_mul, mul_one] using (ht'.mul ht').mul_const C
    exact dh.sub dq.hasDerivWithinAt
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope F F' zero_lt_one
    (fun t ht => (hF t ht).continuousWithinAt)
    (fun t ht => (hF t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have hbound : inner ℝ (gradh (z t) - gradh y) d ≤ (t + t) * C := by
    calc
      _ ≤ ‖gradh (z t) - gradh y‖ * ‖d‖ := real_inner_le_norm _ _
      _ ≤ L * ‖z t - y‖ * ‖d‖ := mul_le_mul_of_nonneg_right
        (hs.grad_lip _ (hz ⟨ht.1.le, ht.2.le⟩) _ hy) (norm_nonneg _)
      _ = _ := by
        dsimp [z, C]
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
        ring
  rw [inner_sub_left] at hbound
  have hle : F' t ≤ inner ℝ (gradh y) d := by
    unfold F'
    linarith only [hbound]
  rw [he] at hle
  have z1 : z 1 = x := by simp [z, d]
  have z0 : z 0 = y := by simp [z]
  simp only [F, z1, z0, one_mul, zero_mul, sub_zero, div_one, C, d] at hle
  linarith only [hle]

theorem solution {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (h : V → ℝ) (gradh : V → V) (g : V → ℝ) (D Q : Set V) (μ L : ℝ)
    (hprob : IsAFBProblem h gradh g D Q μ L)
    (α γ : ℕ → ℝ) (x y w v : ℕ → V) (hrun : IsAFBRun gradh g D Q μ L α γ x y w v) :
    ∀ k : ℕ, x (k + 1) - y k = (α k / (1 + α k)) • (v (k + 1) - v k) ∧
      (1 + α k) * (h (x (k + 1)) - h (y k)) - α k * inner ℝ (gradh (y k)) (v (k + 1) - v k) -
          γ k / 2 * ‖v (k + 1) - v k‖ ^ 2 ≤
        L * α k ^ 2 / (2 * (1 + α k)) * ‖v (k + 1) - v k‖ ^ 2 -
          γ k / 2 * ‖v (k + 1) - v k‖ ^ 2 ∧
      L * α k ^ 2 / (2 * (1 + α k)) * ‖v (k + 1) - v k‖ ^ 2 -
          γ k / 2 * ‖v (k + 1) - v k‖ ^ 2 = 0 := by
  have avg {p q : V} (hp : p ∈ Q) (hq : q ∈ Q) {a : ℝ} (ha : 0 < a) :
      (1 / (1 + a)) • (p + a • q) ∈ Q := by
    rw [smul_add, smul_smul]
    apply hprob.Q_convex hp hq
    · positivity
    · positivity
    · have hden : 0 < 1 + a := by positivity
      field_simp
  have hx (n : ℕ) : x n ∈ Q := by
    induction n with
    | zero => exact hrun.x0_mem
    | succ n ih =>
      rw [hrun.x_eq]
      exact avg ih (hrun.v_mem n).1 (hrun.alpha_pos n)
  have hv (n : ℕ) : v n ∈ Q := by
    cases n with
    | zero => exact hrun.v0_mem
    | succ n => exact (hrun.v_mem n).1
  intro k
  have ha := hrun.alpha_pos k
  have hden : 0 < 1 + α k := by positivity
  have hy : y k ∈ Q := by
    rw [hrun.y_eq]
    exact avg (hx k) (hv k) ha
  have hd : x (k + 1) - y k = (α k / (1 + α k)) • (v (k + 1) - v k) := by
    rw [hrun.x_eq, hrun.y_eq, ← smul_sub, add_sub_add_left_eq_sub, ← smul_sub,
      smul_smul, one_div, div_eq_inv_mul]
  refine ⟨hd, ?_, ?_⟩
  · have hs := segment_bound hprob.Q_convex hprob.h_class (hx (k + 1)) hy
    rw [hd, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hs
    refine sub_le_sub ?_ (le_refl _)
    calc
      _ = (1 + α k) * (h (x (k + 1)) - h (y k) -
          α k / (1 + α k) * inner ℝ (gradh (y k)) (v (k + 1) - v k)) := by
        rw [mul_sub (1 + α k) (_ - _) (_ * _), ← mul_assoc (1 + α k) (_ / _),
          mul_div_cancel₀ _ hden.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hs hden.le
      _ = _ := by field_simp
  · rw [hrun.step_rel, sub_eq_zero]
    field_simp
