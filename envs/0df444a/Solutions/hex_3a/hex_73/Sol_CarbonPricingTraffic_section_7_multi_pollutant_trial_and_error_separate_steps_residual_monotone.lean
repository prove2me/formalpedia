-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_residual_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:05:02.465981+00:00
-- url     : https://prove2.me/submissions/f05990f7-a01b-46d3-8818-53d03bc4f9c8

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (α : ℝ) (hα : 0 < α) (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ≤ 2 * μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∀ k, ∑ j, (lam (k + 2) j - lam (k + 1) j) ^ 2 / w j ≤ ∑ j, (lam (k + 1) j - lam k j) ^ 2 / w j := by
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact le_max_left _ _
  set Cw := ∑ j, w j * ∑ ip, g j ip ^ 2 with hCw
  have hCw0 : 0 ≤ Cw := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hw j).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  set Gt : J → N.Flow → ℝ := fun j x => Inst.totalExt (Inst.constExt g) j x with hGt
  intro k
  set l := lam k with hl
  set l' := lam (k + 1) with hl'
  set dG : J → ℝ := fun j => Gt j (xs l') - Gt j (xs l) with hdG
  set D := ∑ j, (l' j - l j) ^ 2 / w j with hD
  set P := -∑ j, (l' j - l j) * dG j with hP
  set Q := ∑ j, w j * dG j ^ 2 with hQ
  set E := ∑ ip, (xs l' ip - xs l ip) ^ 2 with hE
  have hx := hxs l (hnn k)
  have hx' := hxs l' (hnn (k + 1))
  -- strong monotonicity of the routing response (Lemma 4.1)
  have hPE : μ * E ≤ P :=
    (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g l l' (xs l) (xs l') hx hx').1
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hP0 : 0 ≤ P := le_trans (mul_nonneg hμ.le hE0) hPE
  -- weighted Cauchy–Schwarz: Q ≤ Cw E
  have hQE : Q ≤ Cw * E := by
    have hj : ∀ j, dG j ^ 2 ≤ (∑ ip, g j ip ^ 2) * E := by
      intro j
      have hd : dG j = ∑ ip, g j ip * (xs l' ip - xs l ip) := by
        simp only [hdG, hGt, Inst.totalExt, Inst.constExt, ← Finset.sum_sub_distrib, mul_sub]
      rw [hd]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    calc Q ≤ ∑ j, w j * ((∑ ip, g j ip ^ 2) * E) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hj j) (hw j).le
      _ = Cw * E := by rw [hCw, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  -- weighted co-coercivity: μ Q ≤ Cw P
  have hcoc : μ * Q ≤ Cw * P := by
    have h1 : μ * Q ≤ μ * (Cw * E) := mul_le_mul_of_nonneg_left hQE hμ.le
    have h2 : Cw * (μ * E) ≤ Cw * P := mul_le_mul_of_nonneg_left hPE hCw0
    nlinarith
  -- the projection is nonexpansive coordinatewise
  have hproj : ∀ j, (lam (k + 2) j - l' j) ^ 2 / w j ≤ ((l' j - l j) + α * w j * dG j) ^ 2 / w j := by
    intro j
    apply div_le_div_of_nonneg_right _ (hw j).le
    have e2 : lam (k + 2) j = max 0 (l' j + α * w j * (Gt j (xs l') - B j)) := hstep (k + 1) j
    have e1 : l' j = max 0 (l j + α * w j * (Gt j (xs l) - B j)) := hstep k j
    rw [e2]
    nth_rw 2 [e1]
    have h := abs_max_sub_max_le_abs (l' j + α * w j * (Gt j (xs l') - B j))
      (l j + α * w j * (Gt j (xs l) - B j)) 0
    rw [max_comm (l' j + _), max_comm (l j + _)] at h
    have heq : l' j + α * w j * (Gt j (xs l') - B j) - (l j + α * w j * (Gt j (xs l) - B j)) =
        (l' j - l j) + α * w j * dG j := by
      simp only [hdG]; ring
    rw [heq] at h
    rw [← sq_abs, ← sq_abs ((l' j - l j) + α * w j * dG j)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hexp : ∑ j, ((l' j - l j) + α * w j * dG j) ^ 2 / w j = D - 2 * α * P + α ^ 2 * Q := by
    have hterm : ∀ j, ((l' j - l j) + α * w j * dG j) ^ 2 / w j =
        (l' j - l j) ^ 2 / w j + 2 * α * ((l' j - l j) * dG j) + α ^ 2 * (w j * dG j ^ 2) := by
      intro j
      have := (hw j).ne'
      field_simp
      ring
    rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [hD, hP, hQ]
    ring
  have hsum : ∑ j, (lam (k + 2) j - l' j) ^ 2 / w j ≤ D - 2 * α * P + α ^ 2 * Q := by
    rw [← hexp]
    exact Finset.sum_le_sum fun j _ => hproj j
  have h1 : μ * (α ^ 2 * Q) ≤ α ^ 2 * (Cw * P) := by
    have := mul_le_mul_of_nonneg_left hcoc (sq_nonneg α)
    linarith
  have h2 : α ^ 2 * (Cw * P) ≤ α * (2 * μ * P) := by
    have : α * Cw * P ≤ 2 * μ * P := mul_le_mul_of_nonneg_right hαC hP0
    nlinarith
  have h3 : μ * (α ^ 2 * Q) ≤ μ * (2 * α * P) := by nlinarith
  have h4 : α ^ 2 * Q ≤ 2 * α * P := le_of_mul_le_mul_left h3 hμ
  have hgoal : ∑ j, (lam (k + 2) j - l' j) ^ 2 / w j ≤ D := by linarith
  exact hgoal
