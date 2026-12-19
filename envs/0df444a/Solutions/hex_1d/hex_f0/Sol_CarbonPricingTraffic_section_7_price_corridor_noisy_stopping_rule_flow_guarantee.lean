-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_noisy_stopping_rule_flow_guarantee
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:46:23.271905+00:00
-- url     : https://prove2.me/submissions/bb54da78-d829-40b3-b87b-5b6f951f8dd3

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz
import Theorems.hex_9b.hex_75.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_stopping_rule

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
    (α : ℝ) (hα : 0 < α) (hκ0 : 0 < κ) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α * (obs k j - B j))))
    (V : ℝ) (hV : ∀ k,
      Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ V) :
    ∀ θ > 2 * α * V / (1 - Real.sqrt (1 - α * κ)),
      (∀ n, Real.sqrt (∑ j, (lam n j - lam (n + 1) j) ^ 2) ≤ θ →
        (1 - Real.sqrt (1 - α * κ)) * (μ * Real.sqrt (∑ ip, (xs (lam n) ip - xstar ip) ^ 2)) ≤
          Real.sqrt (∑ j, ∑ ip, g j ip ^ 2) * (θ + α * V)) ∧
      (∃ n, Real.sqrt (∑ j, (lam n j - lam (n + 1) j) ^ 2) ≤ θ) := by
  intro θ hθ
  have hstop := section_7_price_corridor_noisy_stopping_rule N τ μ hμ hsm g B xs hxs ls xstar hxstar
    lo hi hlo hlsb hup hdown κ hκ α hα hκ0 hακ hαC lam h0 obs hstep V hV θ hθ
  refine ⟨fun n hn => ?_, hstop.2⟩
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k =>
      rw [hstep k j]
      exact (hlo j).trans (le_min ((hlsb j).1.trans (hlsb j).2) (le_max_left _ _))
  have hs := hstop.1 n hn
  have hq1 : Real.sqrt (1 - α * κ) ≤ 1 := by
    rw [Real.sqrt_le_one]
    have : 0 < α * κ := mul_pos hα hκ0
    linarith
  have h1q : 0 ≤ 1 - Real.sqrt (1 - α * κ) := by linarith
  set C := ∑ j, ∑ ip, g j ip ^ 2 with hC
  -- flow error is controlled by the price error (Lemma 4.1 and Cauchy–Schwarz)
  have hE : μ ^ 2 * ∑ ip, (xs (lam n) ip - xstar ip) ^ 2 ≤ (∑ j, (lam n j - ls j) ^ 2) * C := by
    have h := (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g ls (lam n) xstar (xs (lam n))
      hxstar (hxs _ (hnn n))).2
    have hcs2 : ∑ ip, (∑ j, (lam n j - ls j) * g j ip) ^ 2 ≤ (∑ j, (lam n j - ls j) ^ 2) * C := by
      calc ∑ ip, (∑ j, (lam n j - ls j) * g j ip) ^ 2
          ≤ ∑ ip, ((∑ j, (lam n j - ls j) ^ 2) * ∑ j, g j ip ^ 2) :=
            Finset.sum_le_sum fun ip _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = (∑ j, (lam n j - ls j) ^ 2) * ∑ ip, ∑ j, g j ip ^ 2 := by rw [Finset.mul_sum]
        _ = (∑ j, (lam n j - ls j) ^ 2) * C := by rw [hC, Finset.sum_comm]
    linarith
  have hflow : μ * Real.sqrt (∑ ip, (xs (lam n) ip - xstar ip) ^ 2) ≤
      Real.sqrt C * Real.sqrt (∑ j, (lam n j - ls j) ^ 2) := by
    rw [← Real.sqrt_mul' _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [← Real.sqrt_sq hμ.le, ← Real.sqrt_mul (sq_nonneg μ)]
    apply Real.sqrt_le_sqrt
    rw [mul_comm C]
    exact hE
  calc (1 - Real.sqrt (1 - α * κ)) * (μ * Real.sqrt (∑ ip, (xs (lam n) ip - xstar ip) ^ 2))
      ≤ (1 - Real.sqrt (1 - α * κ)) * (Real.sqrt C * Real.sqrt (∑ j, (lam n j - ls j) ^ 2)) :=
        mul_le_mul_of_nonneg_left hflow h1q
    _ = Real.sqrt C * ((1 - Real.sqrt (1 - α * κ)) * Real.sqrt (∑ j, (lam n j - ls j) ^ 2)) := by
        ring
    _ ≤ Real.sqrt C * (θ + α * V) := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
