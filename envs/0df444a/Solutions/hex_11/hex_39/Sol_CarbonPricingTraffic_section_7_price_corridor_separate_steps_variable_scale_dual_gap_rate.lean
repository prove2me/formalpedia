-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_separate_steps_variable_scale_dual_gap_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:20:54.391844+00:00
-- url     : https://prove2.me/submissions/d7bb5f7a-9840-49b2-8a20-278b9b9fbf73

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz
import Theorems.hex_5e.hex_c3.Thm_CarbonPricingTraffic_lemma_4_1_multi_value_function

namespace TWDGAux

theorem half (α μ Cw P R Q E : ℝ) (hα : 0 < α) (hμ : 0 < μ) (hCw : 0 ≤ Cw) (hE0 : 0 ≤ E)
    (hE : μ * E ≤ P) (hQE : Q ≤ Cw * E) (h2 : 2 * α * Cw ≤ μ)
    (hamgm : P ≤ R / (4 * α) + α * Q) : α * P ≤ R / 2 := by
  have hP0 : 0 ≤ P := le_trans (mul_nonneg hμ.le hE0) hE
  -- μ Q ≤ Cw P
  have a1 : μ * Q ≤ Cw * P := by
    have b1 := mul_le_mul_of_nonneg_left hQE hμ.le
    have b2 := mul_le_mul_of_nonneg_left hE hCw
    calc μ * Q ≤ μ * (Cw * E) := b1
      _ = Cw * (μ * E) := by ring
      _ ≤ Cw * P := b2
  -- α² Q ≤ α P / 2
  have h1 : μ * (α ^ 2 * Q) ≤ μ * (α * P / 2) := by
    have a3 : α ^ 2 * (μ * Q) ≤ α ^ 2 * (Cw * P) := mul_le_mul_of_nonneg_left a1 (sq_nonneg α)
    have a4 : α * Cw * P ≤ (μ / 2) * P := mul_le_mul_of_nonneg_right (by linarith) hP0
    have a5 : α * (α * Cw * P) ≤ α * ((μ / 2) * P) := mul_le_mul_of_nonneg_left a4 hα.le
    calc μ * (α ^ 2 * Q) = α ^ 2 * (μ * Q) := by ring
      _ ≤ α ^ 2 * (Cw * P) := a3
      _ = α * (α * Cw * P) := by ring
      _ ≤ α * ((μ / 2) * P) := a5
      _ = μ * (α * P / 2) := by ring
  have h1' : α ^ 2 * Q ≤ α * P / 2 := le_of_mul_le_mul_left h1 hμ
  have h3 : α * P ≤ R / 4 + α ^ 2 * Q := by
    have := mul_le_mul_of_nonneg_left hamgm hα.le
    have e : α * (R / (4 * α) + α * Q) = R / 4 + α ^ 2 * Q := by
      field_simp
    linarith
  linarith

end TWDGAux

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (α : ℕ → ℝ) (hα : ∀ k, 0 < α k) (hαC : ∀ k, 2 * α k * (∑ j, w j * ∑ ip, g j ip ^ 2) ≤ μ)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, lo j ≤ lam 0 j ∧ lam 0 j ≤ hi j)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + α k * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    let ψ : (J → ℝ) → ℝ := fun l =>
      sInf ((fun y => Φ y + ∑ j, l j * Inst.totalExt (Inst.constExt g) j y) '' N.feasible) -
        ∑ j, l j * B j
    (∀ n : ℕ, ψ (lam n) ≤ ψ (lam (n + 1))) ∧
    ∀ s : J → ℝ, (∀ j, lo j ≤ s j ∧ s j ≤ hi j) → ∀ n : ℕ,
      (∑ k ∈ Finset.range n, α k) * (ψ s - ψ (lam n)) ≤ (∑ j, (lam 0 j - s j) ^ 2 / w j) / 2 := by
  intro ψ
  have hlh : ∀ j, lo j ≤ hi j := fun j => (h0 j).1.trans (h0 j).2
  have hbox : ∀ k j, lo j ≤ lam k j ∧ lam k j ≤ hi j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact ⟨le_min (hlh j) (le_max_left _ _), min_le_left _ _⟩
  have hnn : ∀ k j, 0 ≤ lam k j := fun k j => (hlo j).trans (hbox k j).1
  obtain ⟨-, hsup, -⟩ := lemma_4_1_multi_value_function N τ Φ hΦ g
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = ∑ j, w j * ∑ ip, g j ip ^ 2 := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hCdef]; exact Finset.sum_nonneg fun j _ => mul_nonneg (hw j).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hαC' : ∀ k, 2 * α k * C ≤ μ := fun k => by rw [hCdef]; exact hαC k
  obtain ⟨G, hG⟩ : ∃ G : ℕ → J → ℝ, ∀ k j, G k j = Inst.totalExt (Inst.constExt g) j (xs (lam k)) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : (J → ℝ) → ℝ, ∀ l, V l =
      sInf ((fun y => Φ y + ∑ j, l j * Inst.totalExt (Inst.constExt g) j y) '' N.feasible) :=
    ⟨_, fun _ => rfl⟩
  have hψ : ∀ l, ψ l = V l - ∑ j, l j * B j := fun l => by rw [hV]
  have hstep' : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α k * w j * (G k j - B j))) := by
    intro k j; rw [hG]; exact hstep k j
  -- supergradient inequality at every iterate
  have hsupk : ∀ k (m : J → ℝ), V m ≤ V (lam k) + ∑ j, (m j - lam k j) * G k j := by
    intro k m
    have := (hsup (lam k) (hnn k) (xs (lam k)) (hxs _ (hnn k))).2 m
    rw [hV, hV]; simpa only [hG] using this
  -- the dual correction term P_k is controlled by the weighted residual
  have hPk : ∀ k, α k * (-∑ j, (lam (k + 1) j - lam k j) * (G (k + 1) j - G k j)) ≤
      (∑ j, (lam (k + 1) j - lam k j) ^ 2 / w j) / 2 := by
    intro k
    have hx1 := hxs _ (hnn k)
    have hx2 := hxs _ (hnn (k + 1))
    have hlip := (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g (lam k) (lam (k + 1)) _ _
      hx1 hx2).1
    simp only [← hG] at hlip
    set E := ∑ ip, (xs (lam (k + 1)) ip - xs (lam k) ip) ^ 2 with hE
    have hQE : ∑ j, w j * (G (k + 1) j - G k j) ^ 2 ≤ C * E := by
      have hj : ∀ j, (G (k + 1) j - G k j) ^ 2 ≤ (∑ ip, g j ip ^ 2) * E := by
        intro j
        have hd : G (k + 1) j - G k j = ∑ ip, g j ip * (xs (lam (k + 1)) ip - xs (lam k) ip) := by
          simp only [hG, Inst.totalExt, Inst.constExt, ← Finset.sum_sub_distrib, mul_sub]
        rw [hd]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      calc ∑ j, w j * (G (k + 1) j - G k j) ^ 2 ≤ ∑ j, w j * ((∑ ip, g j ip ^ 2) * E) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hj j) (hw j).le
        _ = C * E := by rw [hCdef, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    have hamgm : -∑ j, (lam (k + 1) j - lam k j) * (G (k + 1) j - G k j) ≤
        (∑ j, (lam (k + 1) j - lam k j) ^ 2 / w j) / (4 * α k) +
          α k * ∑ j, w j * (G (k + 1) j - G k j) ^ 2 := by
      rw [← Finset.sum_neg_distrib, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hwj := hw j
      have hak := hα k
      have key : ∀ d e : ℝ, -(d * e) ≤ d ^ 2 / w j / (4 * α k) + α k * (w j * e ^ 2) := by
        intro d e
        have e1 : d ^ 2 / w j / (4 * α k) + α k * (w j * e ^ 2) =
            (d ^ 2 + 4 * α k ^ 2 * w j ^ 2 * e ^ 2) / (4 * α k * w j) := by
          field_simp
        rw [e1, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (d + 2 * α k * w j * e)]
      exact key _ _
    exact TWDGAux.half (α k) μ C _ _ _ E (hα k) hμ hC0 (Finset.sum_nonneg fun _ _ => sq_nonneg _) hlip hQE (hαC' k) hamgm
  -- projection variational inequality for the clamp onto [lo j, hi j]
  have hproj : ∀ k (s : J → ℝ), (∀ j, lo j ≤ s j ∧ s j ≤ hi j) → ∀ j,
      (α k * w j * (G k j - B j) - (lam (k + 1) j - lam k j)) * (s j - lam (k + 1) j) ≤ 0 := by
    intro k s hs j
    rw [hstep' k j]
    have key : ∀ u t : ℝ, lo j ≤ t → t ≤ hi j →
        (u - min (hi j) (max (lo j) u)) * (t - min (hi j) (max (lo j) u)) ≤ 0 := by
      intro u t ht1 ht2
      rcases le_total u (lo j) with h1 | h1
      · rw [max_eq_left h1, min_eq_right (hlh j)]; nlinarith
      · rw [max_eq_right h1]
        rcases le_total u (hi j) with h2 | h2
        · rw [min_eq_right h2]; simp
        · rw [min_eq_left h2]; nlinarith
    have e : α k * w j * (G k j - B j) - (min (hi j) (max (lo j) (lam k j + α k * w j * (G k j - B j))) - lam k j) =
        (lam k j + α k * w j * (G k j - B j)) - min (hi j) (max (lo j) (lam k j + α k * w j * (G k j - B j))) := by
      ring
    rw [e]
    exact key _ _ (hs j).1 (hs j).2
  -- ascent: R_k ≤ α k S3_k
  have hasc : ∀ k, ∑ j, (lam (k + 1) j - lam k j) ^ 2 / w j ≤
      α k * ∑ j, (lam (k + 1) j - lam k j) * (G k j - B j) := by
    intro k
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := hproj k (lam k) (hbox k) j
    rw [div_le_iff₀ (hw j)]
    nlinarith
  -- one-step descent for ψ (the "crude" smoothness inequality)
  have hF2 : ∀ k, ψ (lam k) ≤ ψ (lam (k + 1)) +
      (-∑ j, (lam (k + 1) j - lam k j) * (G (k + 1) j - G k j)) -
      ∑ j, (lam (k + 1) j - lam k j) * (G k j - B j) := by
    intro k
    have h := hsupk (k + 1) (lam k)
    rw [hψ, hψ]
    have e : ∑ j, (lam k j - lam (k + 1) j) * G (k + 1) j - ∑ j, lam k j * B j +
        ∑ j, lam (k + 1) j * B j =
        -∑ j, (lam (k + 1) j - lam k j) * (G (k + 1) j - G k j) -
          ∑ j, (lam (k + 1) j - lam k j) * (G k j - B j) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hmono : ∀ k, ψ (lam k) ≤ ψ (lam (k + 1)) := by
    intro k
    have h1 := hF2 k
    have h2 := hasc k
    have h3 := hPk k
    have h4 := mul_le_mul_of_nonneg_left h1 (hα k).le
    by_contra hc
    rw [not_le] at hc
    have h5 := mul_neg_of_pos_of_neg (hα k) (sub_neg.mpr hc)
    have hR0 : 0 ≤ ∑ j, (lam (k + 1) j - lam k j) ^ 2 / w j :=
      Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hw j).le
    nlinarith
  refine ⟨hmono, ?_⟩
  intro s hs
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℝ, ∀ k, E k = ψ s - ψ (lam k) := ⟨_, fun _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ, ∀ k, D k = ∑ j, (lam k j - s j) ^ 2 / w j := ⟨_, fun _ => rfl⟩
  -- one step: E (k+1) ≤ (D k - D (k+1)) / 2
  have hstepE : ∀ k, α k * E (k + 1) ≤ (D k - D (k + 1)) / 2 := by
    intro k
    have hF1 : ψ s ≤ ψ (lam k) + ∑ j, (s j - lam k j) * (G k j - B j) := by
      have h := hsupk k s
      rw [hψ, hψ]
      have e : ∑ j, (s j - lam k j) * G k j - ∑ j, s j * B j + ∑ j, lam k j * B j =
          ∑ j, (s j - lam k j) * (G k j - B j) := by
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      linarith
    have hsplit : ∑ j, (s j - lam k j) * (G k j - B j) =
        ∑ j, (s j - lam (k + 1) j) * (G k j - B j) +
          ∑ j, (lam (k + 1) j - lam k j) * (G k j - B j) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hF3 : α k * ∑ j, (s j - lam (k + 1) j) * (G k j - B j) ≤
        (D k - D (k + 1) - ∑ j, (lam (k + 1) j - lam k j) ^ 2 / w j) / 2 := by
      have h : ∑ j, α k * ((s j - lam (k + 1) j) * (G k j - B j)) ≤
          ∑ j, ((lam k j - s j) ^ 2 / w j - (lam (k + 1) j - s j) ^ 2 / w j -
            (lam (k + 1) j - lam k j) ^ 2 / w j) / 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        have := hproj k s hs j
        have hwj := hw j
        have e : ((lam k j - s j) ^ 2 / w j - (lam (k + 1) j - s j) ^ 2 / w j -
            (lam (k + 1) j - lam k j) ^ 2 / w j) / 2 =
            ((lam (k + 1) j - lam k j) * (s j - lam (k + 1) j)) / w j := by
          field_simp
          ring
        rw [e, le_div_iff₀ hwj]
        nlinarith
      rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at h
      rw [hD, hD]
      exact h
    have h1 := mul_le_mul_of_nonneg_left hF1 (hα k).le
    have h2 := mul_le_mul_of_nonneg_left (hF2 k) (hα k).le
    have h3 := hPk k
    rw [hE]
    rw [hsplit] at h1
    nlinarith
  have hEm : ∀ k, E (k + 1) ≤ E k := by
    intro k
    rw [hE, hE]
    linarith [hmono k]
  have hind : ∀ n : ℕ, (∑ k ∈ Finset.range n, α k) * E n + D n / 2 ≤ D 0 / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hstepE n
      have hA : 0 ≤ ∑ k ∈ Finset.range n, α k := Finset.sum_nonneg fun k _ => (hα k).le
      have h2 := mul_le_mul_of_nonneg_left (hEm n) hA
      rw [Finset.sum_range_succ, add_mul]
      linarith
  intro n
  have h := hind n
  have hDn : 0 ≤ D n := by rw [hD]; exact Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hw j).le
  have e : (∑ k ∈ Finset.range n, α k) * (ψ s - ψ (lam n)) =
      (∑ k ∈ Finset.range n, α k) * E n := by rw [hE]
  rw [e, ← hD 0]
  linarith
