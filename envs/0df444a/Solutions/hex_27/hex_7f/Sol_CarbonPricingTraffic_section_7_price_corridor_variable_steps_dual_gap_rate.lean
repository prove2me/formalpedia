-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_variable_steps_dual_gap_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:04:23.704487+00:00
-- url     : https://prove2.me/submissions/83a8ebf8-728c-433c-ab4d-5dd595a3005d

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz
import Theorems.hex_37.hex_65.Thm_CarbonPricingTraffic_lemma_4_1_emission_cocoercive
import Theorems.hex_5e.hex_c3.Thm_CarbonPricingTraffic_lemma_4_1_multi_value_function

namespace TDGAux

theorem pbound (μ C P R Q : ℝ) (hμ : 0 < μ) (hP : 0 ≤ P) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hcoc : μ * Q ≤ C * P) (hcs : P ^ 2 ≤ R * Q) : μ * P ≤ C * R := by
  rcases hP.eq_or_lt with h | h
  · rw [← h, mul_zero]; exact mul_nonneg hC hR
  · have h1 : μ * P ^ 2 ≤ C * R * P := by
      calc μ * P ^ 2 ≤ μ * (R * Q) := mul_le_mul_of_nonneg_left hcs hμ.le
        _ = R * (μ * Q) := by ring
        _ ≤ R * (C * P) := mul_le_mul_of_nonneg_left hcoc hR
        _ = C * R * P := by ring
    have h2 : μ * P * P ≤ C * R * P := by
      have : μ * P * P = μ * P ^ 2 := by ring
      rw [this]; exact h1
    exact le_of_mul_le_mul_right h2 h

theorem half (α μ C P R : ℝ) (hα : 0 ≤ α) (hμ : 0 < μ) (hR : 0 ≤ R)
    (h2 : 2 * α * C ≤ μ) (hPR : μ * P ≤ C * R) : α * P ≤ R / 2 := by
  have h1 : μ * (α * P) ≤ α * C * R := by
    have := mul_le_mul_of_nonneg_left hPR hα
    calc μ * (α * P) = α * (μ * P) := by ring
      _ ≤ α * (C * R) := this
      _ = α * C * R := by ring
  have h3 : α * C * R ≤ μ * (R / 2) := by
    have := mul_le_mul_of_nonneg_right h2 hR
    calc α * C * R = 2 * α * C * R / 2 := by ring
      _ ≤ μ * R / 2 := by linarith
      _ = μ * (R / 2) := by ring
  exact le_of_mul_le_mul_left (h1.trans h3) hμ

end TDGAux

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (α : ℕ → ℝ) (hα : ∀ k, 0 < α k) (hαC : ∀ k, 2 * α k * (∑ j, ∑ ip, g j ip ^ 2) ≤ μ)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, lo j ≤ lam 0 j ∧ lam 0 j ≤ hi j)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + α k * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    let ψ : (J → ℝ) → ℝ := fun l =>
      sInf ((fun y => Φ y + ∑ j, l j * Inst.totalExt (Inst.constExt g) j y) '' N.feasible) -
        ∑ j, l j * B j
    (∀ n : ℕ, ψ (lam n) ≤ ψ (lam (n + 1))) ∧
    ∀ s : J → ℝ, (∀ j, lo j ≤ s j ∧ s j ≤ hi j) → ∀ n : ℕ,
      (∑ k ∈ Finset.range n, α k) * (ψ s - ψ (lam n)) ≤ (∑ j, (lam 0 j - s j) ^ 2) / 2 := by
  intro ψ
  have hlh : ∀ j, lo j ≤ hi j := fun j => (h0 j).1.trans (h0 j).2
  have hbox : ∀ k j, lo j ≤ lam k j ∧ lam k j ≤ hi j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact ⟨le_min (hlh j) (le_max_left _ _), min_le_left _ _⟩
  have hnn : ∀ k j, 0 ≤ lam k j := fun k j => (hlo j).trans (hbox k j).1
  obtain ⟨-, hsup, -⟩ := lemma_4_1_multi_value_function N τ Φ hΦ g
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = ∑ j, ∑ ip, g j ip ^ 2 := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hCdef]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hαC' : ∀ k, 2 * α k * C ≤ μ := fun k => by rw [hCdef]; exact hαC k
  obtain ⟨G, hG⟩ : ∃ G : ℕ → J → ℝ, ∀ k j, G k j = Inst.totalExt (Inst.constExt g) j (xs (lam k)) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : (J → ℝ) → ℝ, ∀ l, V l =
      sInf ((fun y => Φ y + ∑ j, l j * Inst.totalExt (Inst.constExt g) j y) '' N.feasible) :=
    ⟨_, fun _ => rfl⟩
  have hψ : ∀ l, ψ l = V l - ∑ j, l j * B j := fun l => by rw [hV]
  have hstep' : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α k * (G k j - B j))) := by
    intro k j; rw [hG]; exact hstep k j
  -- supergradient inequality at every iterate
  have hsupk : ∀ k (m : J → ℝ), V m ≤ V (lam k) + ∑ j, (m j - lam k j) * G k j := by
    intro k m
    have := (hsup (lam k) (hnn k) (xs (lam k)) (hxs _ (hnn k))).2 m
    rw [hV, hV]; simpa only [hG] using this
  -- the dual correction term P_k is controlled by the residual
  have hPk : ∀ k, α k * (-∑ j, (lam (k + 1) j - lam k j) * (G (k + 1) j - G k j)) ≤
      (∑ j, (lam (k + 1) j - lam k j) ^ 2) / 2 := by
    intro k
    have hx1 := hxs _ (hnn k)
    have hx2 := hxs _ (hnn (k + 1))
    have hcoc := lemma_4_1_emission_cocoercive N τ μ hμ hsm g (lam k) (lam (k + 1)) _ _ hx1 hx2
    have hlip := (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g (lam k) (lam (k + 1)) _ _
      hx1 hx2).1
    rw [← hCdef] at hcoc
    simp only [← hG] at hcoc hlip
    have hP0 : 0 ≤ -∑ j, (lam (k + 1) j - lam k j) * (G (k + 1) j - G k j) := by
      have : 0 ≤ μ * ∑ ip, (xs (lam (k + 1)) ip - xs (lam k) ip) ^ 2 :=
        mul_nonneg hμ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      linarith
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => lam (k + 1) j - lam k j)
      (fun j => G (k + 1) j - G k j)
    rw [← neg_sq] at hcs
    have hR0 : 0 ≤ ∑ j, (lam (k + 1) j - lam k j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact TDGAux.half (α k) μ C _ _ (hα k).le hμ hR0 (hαC' k)
      (TDGAux.pbound μ C _ _ _ hμ hP0 hR0 hC0 hcoc hcs)
  -- projection variational inequality for the clamp onto [lo j, hi j]
  have hproj : ∀ k (s : J → ℝ), (∀ j, lo j ≤ s j ∧ s j ≤ hi j) → ∀ j,
      (α k * (G k j - B j) - (lam (k + 1) j - lam k j)) * (s j - lam (k + 1) j) ≤ 0 := by
    intro k s hs j
    have key : ∀ u t : ℝ, lo j ≤ t → t ≤ hi j →
        (u - min (hi j) (max (lo j) u)) * (t - min (hi j) (max (lo j) u)) ≤ 0 := by
      intro u t ht1 ht2
      rcases le_total u (lo j) with h1 | h1
      · rw [max_eq_left h1, min_eq_right (hlh j)]; nlinarith
      · rw [max_eq_right h1]
        rcases le_total u (hi j) with h2 | h2
        · rw [min_eq_right h2]; simp
        · rw [min_eq_left h2]; nlinarith
    rw [hstep' k j]
    have e : α k * (G k j - B j) - (min (hi j) (max (lo j) (lam k j + α k * (G k j - B j))) - lam k j) =
        (lam k j + α k * (G k j - B j)) - min (hi j) (max (lo j) (lam k j + α k * (G k j - B j))) := by
      ring
    rw [e]
    exact key _ _ (hs j).1 (hs j).2
  -- ascent: R_k ≤ α S3_k
  have hasc : ∀ k, ∑ j, (lam (k + 1) j - lam k j) ^ 2 ≤
      α k * ∑ j, (lam (k + 1) j - lam k j) * (G k j - B j) := by
    intro k
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := hproj k (lam k) (hbox k) j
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
    have hR0 : 0 ≤ ∑ j, (lam (k + 1) j - lam k j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  refine ⟨hmono, ?_⟩
  intro s hs
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℝ, ∀ k, E k = ψ s - ψ (lam k) := ⟨_, fun _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ, ∀ k, D k = ∑ j, (lam k j - s j) ^ 2 := ⟨_, fun _ => rfl⟩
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
        (D k - D (k + 1) - ∑ j, (lam (k + 1) j - lam k j) ^ 2) / 2 := by
      have h : ∑ j, α k * ((s j - lam (k + 1) j) * (G k j - B j)) ≤
          ∑ j, ((lam k j - s j) ^ 2 - (lam (k + 1) j - s j) ^ 2 -
            (lam (k + 1) j - lam k j) ^ 2) / 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        have := hproj k s hs j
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
  have hDn : 0 ≤ D n := by rw [hD]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e : (∑ k ∈ Finset.range n, α k) * (ψ s - ψ (lam n)) =
      (∑ k ∈ Finset.range n, α k) * E n := by rw [hE]
  rw [e, ← hD 0]
  linarith
