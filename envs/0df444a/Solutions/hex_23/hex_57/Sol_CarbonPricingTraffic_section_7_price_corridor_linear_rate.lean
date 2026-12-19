-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_linear_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:22:54.02439+00:00
-- url     : https://prove2.me/submissions/543c3f1b-6f01-426c-8f46-d7932119d116

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2))
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j)
      (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    ∀ n, ∑ j, (lam n j - ls j) ^ 2 ≤ (1 - α * κ) ^ n * ∑ j, (lam 0 j - ls j) ^ 2 := by
  have hlohi : ∀ j, lo j ≤ hi j := fun j => (hlsb j).1.trans (hlsb j).2
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact (hlo j).trans (le_min (hlohi j) (le_max_left _ _))
  have hclamp : ∀ j (a b : ℝ), |min (hi j) (max (lo j) a) - min (hi j) (max (lo j) b)| ≤ |a - b| := by
    intro j a b
    have h1 := abs_max_sub_max_le_abs a b (lo j)
    rw [max_comm a, max_comm b] at h1
    have h2 := abs_min_sub_min_le_max (hi j) (max (lo j) a) (hi j) (max (lo j) b)
    rw [sub_self, abs_zero] at h2
    exact h2.trans (max_le (abs_nonneg _) h1)
  set Gt : J → N.Flow → ℝ := fun j x => Inst.totalExt (Inst.constExt g) j x with hGt
  set C := ∑ j, ∑ ip, g j ip ^ 2 with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  set D : ℕ → ℝ := fun k => ∑ j, (lam k j - ls j) ^ 2 with hD
  have hD0 : ∀ k, 0 ≤ D k := fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  set E : ℕ → ℝ := fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 with hE
  have hE0 : ∀ k, 0 ≤ E k := fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- the equilibrium price is a fixed point of the projected update
  have hfix : ∀ j, ls j = min (hi j) (max (lo j) (ls j + α * (Gt j xstar - B j))) := by
    intro j
    obtain ⟨h1, h2⟩ := hlsb j
    rcases eq_or_lt_of_le h1 with hl | hl
    · rcases eq_or_lt_of_le h2 with hh | hh
      · -- lo = ls = hi
        have : max (lo j) (ls j + α * (Gt j xstar - B j)) ≥ hi j := by
          rw [← hh, ← hl]; exact le_max_left _ _
        rw [min_eq_left this, hh]
      · -- ls = lo < hi : emissions within budget
        have hd := hdown j hh
        have : ls j + α * (Gt j xstar - B j) ≤ lo j := by
          have : α * (Gt j xstar - B j) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hα.le (by simp only [hGt]; linarith)
          linarith
        rw [max_eq_left this, min_eq_right (hlohi j), hl]
    · have hu := hup j hl
      rcases eq_or_lt_of_le h2 with hh | hh
      · -- lo < ls = hi : emissions at least the budget
        have : hi j ≤ ls j + α * (Gt j xstar - B j) := by
          have : 0 ≤ α * (Gt j xstar - B j) :=
            mul_nonneg hα.le (by simp only [hGt]; linarith)
          linarith
        rw [max_eq_right (by linarith), min_eq_left this, hh]
      · have hd := hdown j hh
        have hz : Gt j xstar - B j = 0 := by simp only [hGt]; linarith
        rw [hz, mul_zero, add_zero, max_eq_right h1, min_eq_right h2]
  -- Cauchy–Schwarz estimates
  have hCS : ∀ d : J → ℝ, ∑ ip, (∑ j, d j * g j ip) ^ 2 ≤ (∑ j, d j ^ 2) * C := by
    intro d
    calc ∑ ip, (∑ j, d j * g j ip) ^ 2 ≤ ∑ ip, ((∑ j, d j ^ 2) * ∑ j, g j ip ^ 2) :=
          Finset.sum_le_sum fun ip _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ j, d j ^ 2) * ∑ ip, ∑ j, g j ip ^ 2 := by rw [Finset.mul_sum]
      _ = (∑ j, d j ^ 2) * C := by rw [hC, Finset.sum_comm]
  have hGdiff : ∀ k, ∑ j, (Gt j (xs (lam k)) - Gt j xstar) ^ 2 ≤ C * E k := by
    intro k
    have hj : ∀ j, (Gt j (xs (lam k)) - Gt j xstar) ^ 2 ≤ (∑ ip, g j ip ^ 2) * E k := by
      intro j
      have hd : Gt j (xs (lam k)) - Gt j xstar = ∑ ip, g j ip * (xs (lam k) ip - xstar ip) := by
        simp only [hGt, Inst.totalExt, Inst.constExt, ← Finset.sum_sub_distrib, mul_sub]
      rw [hd]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    calc ∑ j, (Gt j (xs (lam k)) - Gt j xstar) ^ 2 ≤ ∑ j, (∑ ip, g j ip ^ 2) * E k :=
          Finset.sum_le_sum fun j _ => hj j
      _ = C * E k := by rw [← Finset.sum_mul]
  have hEb : ∀ k, μ ^ 2 * E k ≤ D k * C := by
    intro k
    have h := (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g ls (lam k) xstar (xs (lam k))
      hxstar (hxs _ (hnn k))).2
    have h2 := hCS (fun j => lam k j - ls j)
    change μ ^ 2 * E k ≤ _ at h
    linarith
  -- one step
  have one : ∀ k, D (k + 1) ≤ (1 - α * κ) * D k := by
    intro k
    have hj : ∀ j, (lam (k + 1) j - ls j) ^ 2 ≤
        (lam k j - ls j + α * (Gt j (xs (lam k)) - Gt j xstar)) ^ 2 := by
      intro j
      rw [hstep k j]
      conv_lhs => rw [hfix j]
      have h := hclamp j (lam k j + α * (Gt j (xs (lam k)) - B j))
        (ls j + α * (Gt j xstar - B j))
      have heq : lam k j + α * (Gt j (xs (lam k)) - B j) - (ls j + α * (Gt j xstar - B j)) =
          lam k j - ls j + α * (Gt j (xs (lam k)) - Gt j xstar) := by ring
      rw [heq] at h
      rw [← sq_abs, ← sq_abs (lam k j - ls j + _)]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have hexp : ∑ j, (lam k j - ls j + α * (Gt j (xs (lam k)) - Gt j xstar)) ^ 2 =
        D k + 2 * α * ∑ j, (lam k j - ls j) * (Gt j (xs (lam k)) - Gt j xstar) +
          α ^ 2 * ∑ j, (Gt j (xs (lam k)) - Gt j xstar) ^ 2 := by
      simp only [hD, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h1 : D (k + 1) ≤ D k + 2 * α * ∑ j, (lam k j - ls j) * (Gt j (xs (lam k)) - Gt j xstar) +
        α ^ 2 * ∑ j, (Gt j (xs (lam k)) - Gt j xstar) ^ 2 :=
      (Finset.sum_le_sum fun j _ => hj j).trans hexp.le
    have h2 : ∑ j, (lam k j - ls j) * (Gt j (xs (lam k)) - Gt j xstar) ≤ -(κ * D k) :=
      hκ (lam k) (hnn k)
    -- α² Σ(G − G*)² ≤ α κ D
    have h3 : α ^ 2 * ∑ j, (Gt j (xs (lam k)) - Gt j xstar) ^ 2 ≤ α * κ * D k := by
      have e1 := mul_le_mul_of_nonneg_left (hGdiff k) (sq_nonneg α)
      have e2 : μ ^ 2 * (α ^ 2 * (C * E k)) ≤ μ ^ 2 * (α * κ * D k) := by
        have hE := hEb k
        have q1 : μ ^ 2 * (α ^ 2 * (C * E k)) = α ^ 2 * C * (μ ^ 2 * E k) := by ring
        have q2 : α ^ 2 * C * (μ ^ 2 * E k) ≤ α ^ 2 * C * (D k * C) :=
          mul_le_mul_of_nonneg_left hE (mul_nonneg (sq_nonneg α) hC0)
        have q3 : α ^ 2 * C * (D k * C) = α * D k * (α * C ^ 2) := by ring
        have q4 : α * D k * (α * C ^ 2) ≤ α * D k * (κ * μ ^ 2) :=
          mul_le_mul_of_nonneg_left hαC (mul_nonneg hα.le (hD0 k))
        have q5 : α * D k * (κ * μ ^ 2) = μ ^ 2 * (α * κ * D k) := by ring
        linarith
      have e3 : α ^ 2 * (C * E k) ≤ α * κ * D k := le_of_mul_le_mul_left e2 (pow_pos hμ 2)
      linarith
    have h4 : 2 * α * ∑ j, (lam k j - ls j) * (Gt j (xs (lam k)) - Gt j xstar) ≤
        2 * α * (-(κ * D k)) := mul_le_mul_of_nonneg_left h2 (by linarith)
    have e : (1 - α * κ) * D k = D k + 2 * α * (-(κ * D k)) + α * κ * D k := by ring
    rw [e]
    linarith
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h := one n
    have hc : 0 ≤ 1 - α * κ := by linarith
    calc D (n + 1) ≤ (1 - α * κ) * D n := h
      _ ≤ (1 - α * κ) * ((1 - α * κ) ^ n * D 0) := mul_le_mul_of_nonneg_left ih hc
      _ = (1 - α * κ) ^ (n + 1) * D 0 := by ring
