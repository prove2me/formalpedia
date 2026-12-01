-- Prove2me | solution 1 for BOLDSelect.Balance.gammaRate_ge_min
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T23:35:34.954232+00:00
-- url     : https://prove2.me/submissions/66be2f74-d982-4b16-9ca4-8658b242ab2f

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

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (μ : Fin M → ℝ)
    (a b : Fin M → ℝ) (hA1 : Assumption1 Fam a b)
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (x y : Fin M) (hne : μ x ≠ μ y)
    (hμx : μ x ∈ Ioo (a x) (b x)) (hμy : μ y ∈ Ioo (a y) (b y))
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 (μ x)))
    (hθy : Tendsto (fun n => θ n y) atTop (𝓝 (μ y))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ENNReal.ofReal c * (min (N n x) (N n y) : ℕ) ≤ gammaRate Fam (N n) (θ n) x y := by
  set g := |μ x - μ y|
  have hg : 0 < g := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨cx, hcx, hx1⟩ := hA1 x (g / 4) (by linarith)
  obtain ⟨cy, hcy, hy1⟩ := hA1 y (g / 4) (by linarith)
  refine ⟨min cx cy, lt_min hcx hcy, ?_⟩
  filter_upwards [eventually_near a b μ θ x hμx hθx (g / 4) (by linarith),
    eventually_near a b μ θ y hμy hθy (g / 4) (by linarith)] with n hx hy
  set u := root Fam (N n) (θ n) x y
  have hmin_le : ∀ (K : ℕ) (c' : ℝ), min cx cy ≤ c' → ((min (N n x) (N n y) : ℕ) : ℝ≥0∞) ≤ K →
      ENNReal.ofReal (min cx cy) * (min (N n x) (N n y) : ℕ) ≤ (K : ℝ≥0∞) * ENNReal.ofReal c' := by
    intro K c' hc' hK
    rw [mul_comm]
    exact mul_le_mul' hK (ENNReal.ofReal_le_ofReal hc')
  unfold gammaRate
  by_cases hfx : g / 4 < |u - θ n x|
  · have := ofReal_le_rateE Fam x u (θ n x) cx (hx1 (θ n x) hx.1 u hfx).1
    calc ENNReal.ofReal (min cx cy) * (min (N n x) (N n y) : ℕ)
        ≤ (N n x : ℝ≥0∞) * ENNReal.ofReal cx :=
          hmin_le (N n x) cx (min_le_left _ _) (by exact_mod_cast min_le_left _ _)
      _ ≤ (N n x : ℝ≥0∞) * rateE Fam x u (θ n x) := by gcongr
      _ ≤ _ := le_self_add
  · have hfy : g / 4 < |u - θ n y| := by
      by_contra hcon
      push Not at hcon hfx
      have e1 := abs_le.1 hcon
      have e2 := abs_lt.1 hx.2
      have e3 := abs_lt.1 hy.2
      have e4 := abs_le.1 hfx
      have : |μ x - μ y| < g := abs_lt.2 ⟨by linarith, by linarith⟩
      exact lt_irrefl _ this
    have := ofReal_le_rateE Fam y u (θ n y) cy (hy1 (θ n y) hy.1 u hfy).1
    calc ENNReal.ofReal (min cx cy) * (min (N n x) (N n y) : ℕ)
        ≤ (N n y : ℝ≥0∞) * ENNReal.ofReal cy :=
          hmin_le (N n y) cy (min_le_right _ _) (by exact_mod_cast min_le_right _ _)
      _ ≤ (N n y : ℝ≥0∞) * rateE Fam y u (θ n y) := by gcongr
      _ ≤ _ := le_add_self

