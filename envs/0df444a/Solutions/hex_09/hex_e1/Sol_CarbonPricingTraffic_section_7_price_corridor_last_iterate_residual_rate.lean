-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_last_iterate_residual_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:01:21.353295+00:00
-- url     : https://prove2.me/submissions/ac302101-8bc8-47fd-b509-e937389f9dc3

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz
import Theorems.hex_37.hex_65.Thm_CarbonPricingTraffic_lemma_4_1_emission_cocoercive
import Theorems.hex_b9.hex_ca.Thm_CarbonPricingTraffic_section_7_price_corridor_residual_monotone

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
    (α : ℝ) (hα : 0 < α) (hαC : α * (∑ j, ∑ ip, g j ip ^ 2) ≤ μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    ∀ n : ℕ, ((n : ℝ) + 1) * ∑ j, (lam (n + 1) j - lam n j) ^ 2 ≤ 2 * ∑ j, (lam 0 j - ls j) ^ 2 := by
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
  -- residuals are nonincreasing
  have hmono := section_7_price_corridor_residual_monotone N τ μ hμ hsm g B xs hxs lo hi hlo hlohi α hα
    (by linarith) lam h0 hstep
  set C := ∑ j, ∑ ip, g j ip ^ 2 with hC
  set Gt : J → N.Flow → ℝ := fun j x => Inst.totalExt (Inst.constExt g) j x with hGt
  -- firm nonexpansiveness of the clamp
  have hfirm : ∀ j (u v : ℝ), (min (hi j) (max (lo j) u) - min (hi j) (max (lo j) v)) ^ 2 ≤
      (min (hi j) (max (lo j) u) - min (hi j) (max (lo j) v)) * (u - v) := by
    intro j u v
    set p := min (hi j) (max (lo j) u) - min (hi j) (max (lo j) v) with hp
    have hl := hclamp j u v
    have hm : 0 ≤ p * (u - v) := by
      rcases le_total u v with h | h
      · have : min (hi j) (max (lo j) u) ≤ min (hi j) (max (lo j) v) :=
          min_le_min le_rfl (max_le_max le_rfl h)
        exact mul_nonneg_of_nonpos_of_nonpos (by rw [hp]; linarith) (by linarith)
      · have : min (hi j) (max (lo j) v) ≤ min (hi j) (max (lo j) u) :=
          min_le_min le_rfl (max_le_max le_rfl h)
        exact mul_nonneg (by rw [hp]; linarith) (by linarith)
    have h := mul_le_mul_of_nonneg_left hl (abs_nonneg p)
    rw [abs_mul_abs_self, ← abs_mul, abs_of_nonneg hm] at h
    nlinarith
  -- the equilibrium price is a fixed point of the projected update
  have hfix : ∀ j, ls j = min (hi j) (max (lo j) (ls j + α * (Gt j xstar - B j))) := by
    intro j
    obtain ⟨h1, h2⟩ := hlsb j
    rcases eq_or_lt_of_le h1 with hl | hl
    · rcases eq_or_lt_of_le h2 with hh | hh
      · have : max (lo j) (ls j + α * (Gt j xstar - B j)) ≥ hi j := by
          rw [← hh, ← hl]; exact le_max_left _ _
        rw [min_eq_left this, hh]
      · have hd := hdown j hh
        have : ls j + α * (Gt j xstar - B j) ≤ lo j := by
          have : α * (Gt j xstar - B j) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hα.le (by simp only [hGt]; linarith)
          linarith
        rw [max_eq_left this, min_eq_right (hlohi j), hl]
    · have hu := hup j hl
      rcases eq_or_lt_of_le h2 with hh | hh
      · have : hi j ≤ ls j + α * (Gt j xstar - B j) := by
          have : 0 ≤ α * (Gt j xstar - B j) :=
            mul_nonneg hα.le (by simp only [hGt]; linarith)
          linarith
        rw [max_eq_right (by linarith), min_eq_left this, hh]
      · have hd := hdown j hh
        have hz : Gt j xstar - B j = 0 := by simp only [hGt]; linarith
        rw [hz, mul_zero, add_zero, max_eq_right h1, min_eq_right h2]
  set D : ℕ → ℝ := fun k => ∑ j, (lam k j - ls j) ^ 2 with hD
  set R : ℕ → ℝ := fun k => ∑ j, (lam (k + 1) j - lam k j) ^ 2 with hR
  -- one step: R k ≤ 2 (D k - D (k+1))
  have hone : ∀ k, R k ≤ 2 * (D k - D (k + 1)) := by
    intro k
    set l := lam k with hl
    set dG : J → ℝ := fun j => Gt j (xs l) - Gt j xstar with hdG
    set P := -∑ j, (l j - ls j) * dG j with hP
    set Q := ∑ j, dG j ^ 2 with hQ
    have hxl := hxs l (hnn k)
    have hcoc : μ * Q ≤ C * P :=
      lemma_4_1_emission_cocoercive N τ μ hμ hsm g ls l xstar (xs l) hxstar hxl
    have hP0 : 0 ≤ P := by
      have h := (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g ls l xstar (xs l) hxstar hxl).1
      have : 0 ≤ μ * ∑ ip, (xs l ip - xstar ip) ^ 2 :=
        mul_nonneg hμ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      linarith
    -- per-coordinate estimate
    have hj : ∀ j, (lam (k + 1) j - l j) ^ 2 / 2 ≤ (l j - ls j) ^ 2 - (lam (k + 1) j - ls j) ^ 2 +
        2 * α * ((l j - ls j) * dG j) + 2 * α ^ 2 * dG j ^ 2 := by
      intro j
      have hf := hfirm j (l j + α * (Gt j (xs l) - B j)) (ls j + α * (Gt j xstar - B j))
      rw [← hfix j, ← hstep k j] at hf
      have heq : l j + α * (Gt j (xs l) - B j) - (ls j + α * (Gt j xstar - B j)) =
          (l j - ls j) + α * dG j := by
        simp only [hdG]; ring
      rw [heq] at hf
      nlinarith [sq_nonneg (lam (k + 1) j - l j - 2 * α * dG j)]
    have hsum : R k / 2 ≤ D k - D (k + 1) - 2 * α * P + 2 * α ^ 2 * Q := by
      have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj j
      simp only [hR, hD, hP, hQ, Finset.sum_div, mul_neg, sub_neg_eq_add]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum] at this
      linarith
    have h1 : μ * (α ^ 2 * Q) ≤ α ^ 2 * (C * P) := by
      have := mul_le_mul_of_nonneg_left hcoc (sq_nonneg α)
      linarith
    have h2 : α ^ 2 * (C * P) ≤ α * (μ * P) := by
      have : α * C * P ≤ μ * P := mul_le_mul_of_nonneg_right hαC hP0
      nlinarith
    have h3 : μ * (α ^ 2 * Q) ≤ μ * (α * P) := by nlinarith
    have h4 : α ^ 2 * Q ≤ α * P := le_of_mul_le_mul_left h3 hμ
    linarith
  -- telescoping
  have htel : ∀ n, ∑ k ∈ Finset.range n, R k ≤ 2 * (D 0 - D n) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have := hone m
      linarith
  have hD0 : ∀ n, 0 ≤ D n := fun n => Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- monotone residuals
  have hanti : Antitone R := antitone_nat_of_succ_le fun k => hmono k
  intro n
  have hle : ∀ k ∈ Finset.range (n + 1), R n ≤ R k := fun k hk =>
    hanti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hs := Finset.sum_le_sum hle
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  have := htel (n + 1)
  have := hD0 (n + 1)
  push_cast at hs
  change ((n : ℝ) + 1) * R n ≤ 2 * D 0
  linarith
