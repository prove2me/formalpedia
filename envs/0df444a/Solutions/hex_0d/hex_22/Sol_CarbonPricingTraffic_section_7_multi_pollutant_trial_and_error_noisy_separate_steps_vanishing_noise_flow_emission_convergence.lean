-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_separate_steps_vanishing_noise_flow_emission_convergence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:29:00.729174+00:00
-- url     : https://prove2.me/submissions/78f331c4-5957-4b43-aa6c-c294918b9fb6

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_a4.hex_44.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_noisy_separate_steps_vanishing_noise
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (α : ℝ) (hα : 0 < α) (hκ0 : 0 < κ) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + α * w j * (obs k j - B j)))
    (hnoise : Filter.Tendsto (fun k =>
      Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto lam Filter.atTop (nhds ls) ∧
      Filter.Tendsto (fun n => ∑ ip, (xs (lam n) ip - xstar ip) ^ 2) Filter.atTop (nhds 0) ∧
      (∀ j, Filter.Tendsto (fun n => Inst.totalExt (Inst.constExt g) j (xs (lam n)))
        Filter.atTop (nhds (Inst.totalExt (Inst.constExt g) j xstar))) ∧
      (∀ j, Filter.Tendsto (fun n => obs n j) Filter.atTop
        (nhds (Inst.totalExt (Inst.constExt g) j xstar))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, ∀ j,
        Inst.totalExt (Inst.constExt g) j (xs (lam n)) ≤ B j + ε ∧ obs n j ≤ B j + ε := by
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact le_max_left _ _
  have hlam := (section_7_multi_pollutant_trial_and_error_noisy_separate_steps_vanishing_noise N τ μ hμ
    hsm g B w hw xs hxs ls hls xstar hxstar hB hcs κ hκ α hα hκ0 hακ hαC lam h0 obs hstep hnoise).2
  have hR : Filter.Tendsto (fun n => ∑ ip, (∑ j, (lam n j - ls j) * g j ip) ^ 2)
      Filter.atTop (nhds 0) := by
    have hc : Continuous (fun l : J → ℝ => ∑ ip, (∑ j, (l j - ls j) * g j ip) ^ 2) := by
      fun_prop
    have := (hc.tendsto ls).comp hlam
    simpa [Function.comp_def] using this
  have hflow : Filter.Tendsto (fun n => ∑ ip, (xs (lam n) ip - xstar ip) ^ 2)
      Filter.atTop (nhds 0) := by
    have hR' := hR.div_const (μ ^ 2)
    rw [zero_div] at hR'
    refine squeeze_zero (fun n => Finset.sum_nonneg fun ip _ => sq_nonneg _) (fun n => ?_) hR'
    have h := (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g ls (lam n) xstar (xs (lam n))
      hxstar (hxs (lam n) (hnn n))).2
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hsq0 : ∀ a : ℕ → ℝ, Filter.Tendsto (fun k => a k ^ 2) Filter.atTop (nhds 0) →
      Filter.Tendsto a Filter.atTop (nhds 0) := by
    intro a h1
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h2
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.norm_eq_abs] using h2
  have hco : ∀ ip, Filter.Tendsto (fun k => xs (lam k) ip) Filter.atTop (nhds (xstar ip)) := by
    intro ip
    have h1 : Filter.Tendsto (fun k => (xs (lam k) ip - xstar ip) ^ 2) Filter.atTop (nhds 0) :=
      squeeze_zero (fun k => sq_nonneg _)
        (fun k => Finset.single_le_sum (f := fun i => (xs (lam k) i - xstar i) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ ip)) hflow
    have h3 := hsq0 _ h1
    rw [tendsto_zero_iff_norm_tendsto_zero] at h3
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact h3
  have hGt : ∀ j, Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k)))
      Filter.atTop (nhds (Inst.totalExt (Inst.constExt g) j xstar)) := by
    intro j
    simp only [Inst.totalExt, Inst.constExt]
    exact tendsto_finsetSum _ fun ip _ => (hco ip).const_mul _
  have hobs : ∀ j, Filter.Tendsto (fun k => obs k j) Filter.atTop
      (nhds (Inst.totalExt (Inst.constExt g) j xstar)) := by
    intro j
    have hd : Filter.Tendsto (fun k => obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k)))
        Filter.atTop (nhds 0) := by
      have hd2 : Filter.Tendsto
          (fun k => w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)
          Filter.atTop (nhds 0) := by
        have h2 := hnoise.pow 2
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h2
        refine squeeze_zero (fun k => mul_nonneg (hw j).le (sq_nonneg _)) (fun k => ?_) h2
        rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _))]
        exact Finset.single_le_sum
          (f := fun i => w i * (obs k i - Inst.totalExt (Inst.constExt g) i (xs (lam k))) ^ 2)
          (fun i _ => mul_nonneg (hw i).le (sq_nonneg _)) (Finset.mem_univ j)
      have hd3 := hd2.const_mul (w j)⁻¹
      rw [mul_zero] at hd3
      have hd4 : Filter.Tendsto
          (fun k => (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)
          Filter.atTop (nhds 0) :=
        hd3.congr fun k => by field_simp [(hw j).ne']
      exact hsq0 _ hd4
    have := hd.add (hGt j)
    simpa only [sub_add_cancel, zero_add] using this
  refine ⟨hlam, hflow, hGt, hobs, fun ε hε => ?_⟩
  rw [Filter.eventually_all]
  intro j
  have hlt : Inst.totalExt (Inst.constExt g) j xstar < B j + ε := by
    have := hB j; linarith
  exact (((hGt j).eventually (gt_mem_nhds hlt)).and ((hobs j).eventually (gt_mem_nhds hlt))).mono
    fun k hk => ⟨hk.1.le, hk.2.le⟩
