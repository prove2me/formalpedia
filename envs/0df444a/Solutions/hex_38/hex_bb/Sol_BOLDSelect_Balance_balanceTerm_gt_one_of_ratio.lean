-- Prove2me | solution 1 for BOLDSelect.Balance.balanceTerm_gt_one_of_ratio
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T23:35:33.848289+00:00
-- url     : https://prove2.me/submissions/7e2d49ae-a5ad-41da-9c6c-41e2c1d1aea3

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_af.hex_02.Thm_BOLDSelect_Balance_root_spec
import Theorems.hex_42.hex_22.Thm_BOLDSelect_Balance_root_near_of_ratio
import Theorems.hex_9f.hex_55.Thm_BOLDSelect_Balance_rateI_self_eq_zero
import Theorems.hex_5c.hex_03.Thm_BOLDSelect_Balance_gammaRate_le_of_mem_uIcc
import Theorems.hex_bc.hex_66.Thm_BOLDSelect_Balance_rateI_nonneg

open MeasureTheory Filter Topology Set
open scoped ENNReal
open BOLDSelect.Balance

/-- the root of (10) at a state whose parameters lie in the parameter spaces -/
private lemma root_spec_of_mem {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hx : θ x ∈ Θ x) (hy : θ y ∈ Θ y) :
    root Fam N θ x y ∈ uIcc (θ x) (θ y) ∧
      (N x : ℝ) * rateD Fam x (root Fam N θ x y) (θ x) +
        (N y : ℝ) * rateD Fam y (root Fam N θ x y) (θ y) = 0 := by
  obtain ⟨hix, hmx⟩ := hΘ.2.1 x _ hx
  obtain ⟨hiy, hmy⟩ := hΘ.2.1 y _ hy
  exact root_spec Fam N θ x y (hFam _ _) hix hmx (hFam _ _) hiy hmy
    (fun u hu => hΘ.2.2 x y _ hx _ hy u hu)
    (fun u hu => hΘ.2.2 y x _ hy _ hx u (by rwa [uIcc_comm]))

/-- `rateE` from a strict upper bound in `EReal` -/
private lemma rateE_le_ofReal {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M) (u θ c : ℝ)
    (hc : 0 ≤ c) (h : rateI Fam x u θ ≤ (c : EReal)) : rateE Fam x u θ ≤ ENNReal.ofReal c := by
  unfold rateE
  calc (rateI Fam x u θ).toENNReal ≤ ((c : ℝ) : EReal).toENNReal := EReal.toENNReal_le_toENNReal h
    _ = ENNReal.ofReal c := by
      rw [show ((c : ℝ) : EReal) = ((ENNReal.ofReal c : ℝ≥0∞) : EReal) by
        rw [EReal.coe_ennreal_ofReal, max_eq_left hc], EReal.toENNReal_coe]

/-- `rateE` from a lower bound in `EReal` -/
private lemma ofReal_le_rateE {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M) (u θ c : ℝ)
    (h : (c : EReal) ≤ rateI Fam x u θ) : ENNReal.ofReal c ≤ rateE Fam x u θ := by
  unfold rateE
  by_cases hc : c ≤ 0
  · rw [ENNReal.ofReal_of_nonpos hc]; exact zero_le
  push Not at hc
  calc ENNReal.ofReal c = ((c : ℝ) : EReal).toENNReal := by
        rw [show ((c : ℝ) : EReal) = ((ENNReal.ofReal c : ℝ≥0∞) : EReal) by
          rw [EReal.coe_ennreal_ofReal, max_eq_left hc.le], EReal.toENNReal_coe]
    _ ≤ (rateI Fam x u θ).toENNReal := EReal.toENNReal_le_toENNReal h

/-- both sample means eventually sit in small boxes around the true means, inside `H` -/
private lemma eventually_near {M : ℕ} (a b : Fin M → ℝ) (μ : Fin M → ℝ) (θ : ℕ → Fin M → ℝ) (x : Fin M)
    (hμx : μ x ∈ Ioo (a x) (b x)) (hθx : Tendsto (fun n => θ n x) atTop (𝓝 (μ x))) (ε : ℝ)
    (hε : 0 < ε) : ∀ᶠ n in atTop, θ n x ∈ Icc (a x) (b x) ∧ |θ n x - μ x| < ε := by
  have h1 : ∀ᶠ n in atTop, θ n x ∈ Icc (a x) (b x) := hθx (Icc_mem_nhds hμx.1 hμx.2)
  have h2 : ∀ᶠ n in atTop, |θ n x - μ x| < ε := by
    have := (Metric.tendsto_nhds.1 hθx) ε hε
    filter_upwards [this] with n hn; rwa [Real.dist_eq] at hn
  exact h1.and h2

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b)
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (x y : Fin M) (hne : μ x ≠ μ y)
    (hμx : μ x ∈ Ioo (a x) (b x)) (hμy : μ y ∈ Ioo (a y) (b y))
    (hθΘ : ∀ n z, θ n z ∈ Θ z)
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 (μ x)))
    (hθy : Tendsto (fun n => θ n y) atTop (𝓝 (μ y))) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, L * N n x ≤ N n y → 0 < N n y →
      1 < rateE Fam x (root Fam (N n) (θ n) x y) (θ n x) /
        rateE Fam y (root Fam (N n) (θ n) x y) (θ n y) := by
  set g := |μ x - μ y|
  have hg : 0 < g := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨c, hc, hc1⟩ := hA1 x (g / 4) (by linarith)
  obtain ⟨δ, hδ, hδ2⟩ := (hA2 y).2 (c / 2) (by linarith)
  set ε := min (δ / 2) (g / 4)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  obtain ⟨L, hL, hroot⟩ := root_near_of_ratio Fam μ Θ a b hΘ hA1 hA2 θ x y hne hμx hμy hθx hθy
    ε hε
  refine ⟨L, hL, ?_⟩
  filter_upwards [hroot, eventually_near a b μ θ x hμx hθx (g / 4) (by linarith),
    eventually_near a b μ θ y hμy hθy (g / 4) (by linarith)] with n hn hx hy hLN hpos
  obtain ⟨hmem, heq⟩ := root_spec_of_mem Fam hFam μ Θ a b hΘ (N n) (θ n) x y (hθΘ n x) (hθΘ n y)
  set u := root Fam (N n) (θ n) x y
  have hu := hn (N n x) (N n y) u hmem heq hLN hpos
  have hεδ : ε ≤ δ / 2 := min_le_left _ _
  have hεg : ε ≤ g / 4 := min_le_right _ _
  -- the rate of `y` at `u` is small
  have hIy : rateE Fam y u (θ n y) ≤ ENNReal.ofReal (c / 2) :=
    rateE_le_ofReal Fam y u (θ n y) (c / 2) (by linarith)
      (hδ2 (θ n y) hy.1 u (by linarith)).1.le
  -- the rate of `x` at `u` is large
  have hfar : g / 4 < |u - θ n x| := by
    by_contra hcon
    push Not at hcon
    have e1 := abs_le.1 hcon
    have e2 := abs_lt.1 hx.2
    have e3 := abs_lt.1 hy.2
    have e4 := abs_le.1 hu
    have : |μ x - μ y| < g := abs_lt.2 ⟨by linarith, by linarith⟩
    exact lt_irrefl _ this
  have hIx : ENNReal.ofReal c ≤ rateE Fam x u (θ n x) :=
    ofReal_le_rateE Fam x u (θ n x) c (hc1 (θ n x) hx.1 u hfar).1
  calc (1 : ℝ≥0∞) < 2 := by norm_num
    _ = ENNReal.ofReal c / ENNReal.ofReal (c / 2) := by
        rw [← ENNReal.ofReal_div_of_pos (by linarith)]
        rw [show c / (c / 2) = 2 by field_simp]; simp
    _ ≤ rateE Fam x u (θ n x) / rateE Fam y u (θ n y) := ENNReal.div_le_div hIx hIy

