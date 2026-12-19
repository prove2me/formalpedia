-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_price_corridor
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:43:42.78378+00:00
-- url     : https://prove2.me/submissions/2f86b80d-9af2-4a12-b366-5ae1f216399b

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (α : ℝ) (hα : 0 < α)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    (∀ k, ∑ j, (lam (k + 1) j - ls j) ^ 2 ≤ ∑ j, (lam k j - ls j) ^ 2 -
      α * (2 * μ - α * ∑ j, ∑ ip, g j ip ^ 2) * ∑ ip, (xs (lam k) ip - xstar ip) ^ 2) ∧
    (α * ∑ j, ∑ ip, g j ip ^ 2 < 2 * μ →
      Filter.Tendsto (fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2) Filter.atTop (nhds 0)) := by
  set C := ∑ j, ∑ ip, g j ip ^ 2 with hC
  set Gt : J → N.Flow → ℝ := fun j x => Inst.totalExt (Inst.constExt g) j x with hGt
  have hlohi : ∀ j, lo j ≤ hi j := fun j => (hlsb j).1.trans (hlsb j).2
  have hls : ∀ j, 0 ≤ ls j := fun j => (hlo j).trans (hlsb j).1
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j; cases k with
    | zero => exact h0 j
    | succ k =>
      rw [hstep k j]
      exact (hlo j).trans (le_min (hlohi j) (le_max_left _ _))
  -- clamping to [lo, hi] is 1-Lipschitz
  have hclamp : ∀ j (a b : ℝ), |min (hi j) (max (lo j) a) - min (hi j) (max (lo j) b)| ≤ |a - b| := by
    intro j a b
    have h1 := abs_max_sub_max_le_abs a b (lo j)
    rw [max_comm a, max_comm b] at h1
    have h2 := abs_min_sub_min_le_max (hi j) (max (lo j) a) (hi j) (max (lo j) b)
    rw [sub_self, abs_zero] at h2
    exact h2.trans (max_le (abs_nonneg _) h1)
  -- the corridor equilibrium price vector is a fixed point of the clamped update
  have hfix : ∀ j, ls j = min (hi j) (max (lo j) (ls j + α * (Gt j xstar - B j))) := by
    intro j
    obtain ⟨h1, h2⟩ := hlsb j
    rcases lt_trichotomy (Gt j xstar) (B j) with hlt | heq | hgt
    · have hl : ls j = lo j := by
        by_contra hne
        have := hup j (lt_of_le_of_ne h1 (Ne.symm hne))
        simp only [hGt] at hlt; linarith
      have : ls j + α * (Gt j xstar - B j) ≤ lo j := by
        have := mul_neg_of_pos_of_neg hα (by linarith : Gt j xstar - B j < 0); linarith
      rw [max_eq_left this, min_eq_right (hlohi j)]; exact hl
    · rw [heq, sub_self, mul_zero, add_zero, max_eq_right h1, min_eq_right h2]
    · have hh : ls j = hi j := by
        by_contra hne
        have := hdown j (lt_of_le_of_ne h2 hne)
        simp only [hGt] at hgt; linarith
      have hv : hi j ≤ ls j + α * (Gt j xstar - B j) := by
        have := mul_pos hα (by linarith : 0 < Gt j xstar - B j); linarith
      rw [max_eq_right ((hlohi j).trans hv), min_eq_left hv]; exact hh
  have step : ∀ k, ∑ j, (lam (k + 1) j - ls j) ^ 2 ≤ ∑ j, (lam k j - ls j) ^ 2 -
      α * (2 * μ - α * C) * ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 := by
    intro k
    set x := xs (lam k)
    have hx := hxs (lam k) (hnn k)
    set E := ∑ ip, (x ip - xstar ip) ^ 2
    -- nonexpansive projection
    have hne : ∀ j, (lam (k + 1) j - ls j) ^ 2 ≤
        ((lam k j - ls j) + α * (Gt j x - Gt j xstar)) ^ 2 := by
      intro j
      rw [hstep k j]
      conv_lhs => rw [hfix j]
      have h := hclamp j (lam k j + α * (Gt j x - B j)) (ls j + α * (Gt j xstar - B j))
      have heq : lam k j + α * (Gt j x - B j) - (ls j + α * (Gt j xstar - B j)) =
          (lam k j - ls j) + α * (Gt j x - Gt j xstar) := by ring
      rw [heq] at h
      calc _ = |min (hi j) (max (lo j) (lam k j + α * (Gt j x - B j))) -
            min (hi j) (max (lo j) (ls j + α * (Gt j xstar - B j)))| ^ 2 :=
            (sq_abs _).symm
        _ ≤ |(lam k j - ls j) + α * (Gt j x - Gt j xstar)| ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h 2
        _ = _ := sq_abs _
    have h1 : ∑ j, (lam (k + 1) j - ls j) ^ 2 ≤ ∑ j, (lam k j - ls j) ^ 2 +
        2 * α * ∑ j, (lam k j - ls j) * (Gt j x - Gt j xstar) +
        α ^ 2 * ∑ j, (Gt j x - Gt j xstar) ^ 2 := by
      calc _ ≤ ∑ j, ((lam k j - ls j) + α * (Gt j x - Gt j xstar)) ^ 2 :=
            Finset.sum_le_sum fun j _ => hne j
        _ = _ := by
            simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            · congr 1
              exact Finset.sum_congr rfl fun j _ => by ring
            · exact Finset.sum_congr rfl fun j _ => by ring
    -- variational inequality (strong monotonicity)
    obtain ⟨h2, -⟩ := lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g ls (lam k) xstar x
      hxstar hx
    have h2' : μ * E ≤ -∑ j, (lam k j - ls j) * (Gt j x - Gt j xstar) := h2
    -- Cauchy–Schwarz
    have h3 : ∑ j, (Gt j x - Gt j xstar) ^ 2 ≤ C * E := by
      rw [hC, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      have hd : Gt j x - Gt j xstar = ∑ ip, g j ip * (x ip - xstar ip) := by
        simp only [hGt, Inst.totalExt, Inst.constExt, ← Finset.sum_sub_distrib, mul_sub]
      rw [hd]
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hE : 0 ≤ E := Finset.sum_nonneg fun ip _ => sq_nonneg _
    have h4 : α ^ 2 * ∑ j, (Gt j x - Gt j xstar) ^ 2 ≤ α ^ 2 * (C * E) :=
      mul_le_mul_of_nonneg_left h3 (sq_nonneg α)
    have h5 : 2 * α * ∑ j, (lam k j - ls j) * (Gt j x - Gt j xstar) ≤ 2 * α * (-(μ * E)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  refine ⟨step, fun hlt => ?_⟩
  set c := α * (2 * μ - α * C)
  have hc : 0 < c := mul_pos hα (by linarith)
  set D : ℕ → ℝ := fun k => ∑ j, (lam k j - ls j) ^ 2
  set E : ℕ → ℝ := fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2
  have hE0 : ∀ k, 0 ≤ E k := fun k => Finset.sum_nonneg fun ip _ => sq_nonneg _
  have hD0 : ∀ k, 0 ≤ D k := fun k => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hpart : ∀ n, c * ∑ k ∈ Finset.range n, E k ≤ D 0 - D n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      have := step n
      change D (n + 1) ≤ D n - c * E n at this
      linarith
  have hsum : Summable E := by
    apply summable_of_sum_range_le hE0 (c := D 0 / c)
    intro n
    rw [le_div_iff₀ hc]
    have := hpart n
    linarith [hD0 n]
  exact hsum.tendsto_atTop_zero
