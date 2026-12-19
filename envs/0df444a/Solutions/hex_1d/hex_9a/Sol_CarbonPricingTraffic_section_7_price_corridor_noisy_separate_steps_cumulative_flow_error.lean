-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_noisy_separate_steps_cumulative_flow_error
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:51:01.162007+00:00
-- url     : https://prove2.me/submissions/dfff73d8-89c9-4fb0-b1e9-66970d0d91c6

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_c4.hex_ae.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_separate_steps_cumulative_price_error
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α * w j * (obs k j - B j)))) :
    (∀ N : ℕ, μ * (1 - Real.sqrt (1 - α * κ)) * ∑ n ∈ Finset.range N, Real.sqrt (∑ ip, (xs (lam n) ip - xstar ip) ^ 2) ≤
      Real.sqrt (∑ j, w j * ∑ ip, g j ip ^ 2) *
        (Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
          α * ∑ k ∈ Finset.range N, Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2))) ∧
    (0 < κ → Summable (fun k => Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)) →
      Summable (fun n => Real.sqrt (∑ ip, (xs (lam n) ip - xstar ip) ^ 2))) := by
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k =>
      rw [hstep k j]
      exact le_min ((hlo j).trans ((hlsb j).1.trans (hlsb j).2)) ((hlo j).trans (le_max_left _ _))
  obtain ⟨hcum, hsumm⟩ := section_7_price_corridor_noisy_separate_steps_cumulative_price_error N τ μ hμ hsm g B w hw xs hxs ls xstar hxstar lo hi hlo hlsb hup hdown κ hκ α hα hακ hαC lam h0 obs hstep
  set Cw := ∑ j, w j * ∑ ip, g j ip ^ 2 with hCw
  have hCw0 : 0 ≤ Cw := Finset.sum_nonneg fun j _ => mul_nonneg (hw j).le
    (Finset.sum_nonneg fun ip _ => sq_nonneg _)
  -- pointwise flow bound
  have hpt : ∀ n, μ * Real.sqrt (∑ ip, (xs (lam n) ip - xstar ip) ^ 2) ≤ Real.sqrt Cw * Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) := by
    intro n
    have hL := (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g ls (lam n) xstar (xs (lam n))
      hxstar (hxs (lam n) (hnn n))).2
    have hcs : ∀ ip, (∑ j, (lam n j - ls j) * g j ip) ^ 2 ≤
        (∑ j, (lam n j - ls j) ^ 2 / w j) * (∑ j, w j * g j ip ^ 2) := by
      intro ip
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j => (lam n j - ls j) / Real.sqrt (w j)) (fun j => Real.sqrt (w j) * g j ip)
      have e1 : ∀ j, (lam n j - ls j) / Real.sqrt (w j) * (Real.sqrt (w j) * g j ip) =
          (lam n j - ls j) * g j ip := fun j => by
        have := Real.sqrt_pos.mpr (hw j)
        field_simp
      have e2 : ∀ j, ((lam n j - ls j) / Real.sqrt (w j)) ^ 2 = (lam n j - ls j) ^ 2 / w j :=
        fun j => by rw [div_pow, Real.sq_sqrt (hw j).le]
      have e3 : ∀ j, (Real.sqrt (w j) * g j ip) ^ 2 = w j * g j ip ^ 2 :=
        fun j => by rw [mul_pow, Real.sq_sqrt (hw j).le]
      simp only [e1, e2, e3] at h
      exact h
    have hsumip : ∑ ip, (∑ j, (lam n j - ls j) * g j ip) ^ 2 ≤
        (∑ j, (lam n j - ls j) ^ 2 / w j) * Cw := by
      calc ∑ ip, (∑ j, (lam n j - ls j) * g j ip) ^ 2
          ≤ ∑ ip, (∑ j, (lam n j - ls j) ^ 2 / w j) * (∑ j, w j * g j ip ^ 2) :=
            Finset.sum_le_sum fun ip _ => hcs ip
        _ = (∑ j, (lam n j - ls j) ^ 2 / w j) * Cw := by
            rw [← Finset.mul_sum, hCw, Finset.sum_comm]
            congr 1
            exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    have hS0 : 0 ≤ ∑ j, (lam n j - ls j) ^ 2 / w j :=
      Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hw j).le
    rw [← Real.sqrt_mul hCw0, mul_comm Cw]
    rw [show μ * Real.sqrt (∑ ip, (xs (lam n) ip - xstar ip) ^ 2) = Real.sqrt (μ ^ 2 * ∑ ip, (xs (lam n) ip - xstar ip) ^ 2) by
      rw [Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ.le]]
    exact Real.sqrt_le_sqrt (hL.trans hsumip)
  have hcumx : ∀ N : ℕ, μ * (1 - Real.sqrt (1 - α * κ)) * ∑ n ∈ Finset.range N, Real.sqrt (∑ ip, (xs (lam n) ip - xstar ip) ^ 2) ≤
      Real.sqrt Cw * (Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
        α * ∑ k ∈ Finset.range N, Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)) := by
    intro N
    have h1 := hcum N
    by_cases hq : 0 ≤ 1 - Real.sqrt (1 - α * κ)
    · have h2 : μ * ∑ n ∈ Finset.range N, Real.sqrt (∑ ip, (xs (lam n) ip - xstar ip) ^ 2) ≤
          Real.sqrt Cw * ∑ n ∈ Finset.range N, Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_le_sum fun n _ => hpt n
      have h3 := mul_le_mul_of_nonneg_left h2 hq
      have h4 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg Cw)
      nlinarith
    · rw [not_le] at hq
      have hX : 0 ≤ ∑ n ∈ Finset.range N, Real.sqrt (∑ ip, (xs (lam n) ip - xstar ip) ^ 2) :=
        Finset.sum_nonneg fun n _ => Real.sqrt_nonneg _
      have hE : 0 ≤ ∑ k ∈ Finset.range N, Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) :=
        Finset.sum_nonneg fun k _ => Real.sqrt_nonneg _
      have hs0 : 0 ≤ Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) := Real.sqrt_nonneg _
      have hlhs : μ * (1 - Real.sqrt (1 - α * κ)) * ∑ n ∈ Finset.range N, Real.sqrt (∑ ip, (xs (lam n) ip - xstar ip) ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hμ.le hq.le) hX
      have hrhs : 0 ≤ Real.sqrt Cw * (Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
          α * ∑ k ∈ Finset.range N, Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)) :=
        mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hs0 (mul_nonneg hα.le hE))
      linarith
  refine ⟨hcumx, fun hκ0 hsum => ?_⟩
  have hs := hsumm hκ0 hsum
  refine Summable.of_nonneg_of_le (fun n => Real.sqrt_nonneg _) (fun n => ?_)
    (hs.mul_left (Real.sqrt Cw / μ))
  rw [div_mul_eq_mul_div, le_div_iff₀ hμ, mul_comm]
  exact hpt n
