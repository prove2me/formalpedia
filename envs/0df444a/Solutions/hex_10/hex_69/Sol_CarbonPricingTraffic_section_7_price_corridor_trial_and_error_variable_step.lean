-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_trial_and_error_variable_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:08:27.030955+00:00
-- url     : https://prove2.me/submissions/719454f0-6608-4af3-bfb5-f3fca6005178

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_24.hex_41.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_price_corridor

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (α : ℕ → ℝ) (hα : ∀ k, 0 < α k)
    (hαC : ∀ k, α k * ∑ j, ∑ ip, g j ip ^ 2 ≤ μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + α k * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    (∀ k, ∑ j, (lam (k + 1) j - ls j) ^ 2 ≤ ∑ j, (lam k j - ls j) ^ 2 -
      α k * μ * ∑ ip, (xs (lam k) ip - xstar ip) ^ 2) ∧
    (∀ n, μ * ∑ k ∈ Finset.range n, α k * ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 ≤
      ∑ j, (lam 0 j - ls j) ^ 2) ∧
    (¬ Summable α → ∀ ε > 0, ∀ n₀ : ℕ, ∃ k ≥ n₀, ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 < ε) := by
  set C := ∑ j, ∑ ip, g j ip ^ 2 with hC
  set E : ℕ → ℝ := fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 with hE
  set D : ℕ → ℝ := fun k => ∑ j, (lam k j - ls j) ^ 2 with hD
  have hE0 : ∀ k, 0 ≤ E k := fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD0 : ∀ k, 0 ≤ D k := fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k =>
      rw [hstep k j]
      exact le_min ((hlo j).trans ((hlsb j).1.trans (hlsb j).2)) ((hlo j).trans (le_max_left _ _))
  -- one-step Fejér inequality with step α k
  have fej : ∀ k, D (k + 1) ≤ D k - α k * (2 * μ - α k * C) * E k := by
    intro k
    let lam' : ℕ → J → ℝ := fun n => Nat.rec (lam k)
      (fun _ l j => min (hi j) (max (lo j) (l j + α k * (Inst.totalExt (Inst.constExt g) j (xs l) - B j)))) n
    have h1 := (section_7_multi_pollutant_trial_and_error_price_corridor N τ μ hμ hsm g B (α k) (hα k) xs hxs
      ls xstar hxstar lo hi hlo hlsb hup hdown lam' (fun j => hnn k j) (fun n j => rfl)).1 0
    have hl1 : lam' (0 + 1) = lam (k + 1) := by
      funext j; rw [hstep k j]; rfl
    have hl0 : lam' 0 = lam k := rfl
    rw [hl1, hl0] at h1
    exact h1
  have step : ∀ k, D (k + 1) ≤ D k - α k * μ * E k := by
    intro k
    have h := fej k
    have : α k * μ * E k ≤ α k * (2 * μ - α k * C) * E k := by
      apply mul_le_mul_of_nonneg_right _ (hE0 k)
      apply mul_le_mul_of_nonneg_left _ (hα k).le
      linarith [hαC k]
    linarith
  have tele : ∀ n, D n + μ * ∑ k ∈ Finset.range n, α k * E k ≤ D 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have := step n
      nlinarith
  refine ⟨step, fun n => by linarith [tele n, hD0 n], ?_⟩
  intro hdiv ε hε n₀
  by_contra hc
  push Not at hc
  apply hdiv
  apply summable_of_sum_range_le (fun k => (hα k).le)
    (c := ∑ k ∈ Finset.range n₀, α k + D 0 / (μ * ε))
  intro n
  have hmono : ∑ k ∈ Finset.range n, α k ≤ ∑ k ∈ Finset.range (n₀ + n), α k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
      (fun k _ _ => (hα k).le)
  rw [← Finset.sum_range_add_sum_Ico _ (show n₀ ≤ n₀ + n by omega)] at hmono
  have hIco : ε * ∑ k ∈ Finset.Ico n₀ (n₀ + n), α k ≤ D 0 / μ := by
    have h1 : ε * ∑ k ∈ Finset.Ico n₀ (n₀ + n), α k ≤
        ∑ k ∈ Finset.Ico n₀ (n₀ + n), α k * E k := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      have := hc k (Finset.mem_Ico.mp hk).1
      nlinarith [hα k]
    have h2 : ∑ k ∈ Finset.Ico n₀ (n₀ + n), α k * E k ≤
        ∑ k ∈ Finset.range (n₀ + n), α k * E k :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by
        simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega)
        (fun k _ _ => mul_nonneg (hα k).le (hE0 k))
    have h3 := tele (n₀ + n)
    have h4 := hD0 (n₀ + n)
    rw [le_div_iff₀ hμ]
    nlinarith
  have : ∑ k ∈ Finset.Ico n₀ (n₀ + n), α k ≤ D 0 / (μ * ε) := by
    rw [le_div_iff₀ (mul_pos hμ hε)]
    rw [le_div_iff₀ hμ] at hIco
    nlinarith
  linarith
