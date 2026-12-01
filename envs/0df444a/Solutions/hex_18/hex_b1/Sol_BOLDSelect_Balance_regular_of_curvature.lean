-- Prove2me | solution 1 for BOLDSelect.Balance.regular_of_curvature
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T02:39:10.99018+00:00
-- url     : https://prove2.me/submissions/9e5acba5-5650-45fa-a2bb-c5f86e36dbf0

import Mathlib
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_ca.hex_d5.Thm_BOLDSelect_Balance_rateD_self_eq_zero

open MeasureTheory Filter Topology Set
open scoped ENNReal

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ) (Θ : Fin M → Set ℝ)
    (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b) (x : Fin M) (D2 : ℝ → ℝ → ℝ)
    (hD2 : ∀ θ ∈ Θ x, ∀ u, (u, θ) ∈ effDom Fam x →
      HasDerivAt (fun v => rateD Fam x v θ) (D2 u θ) u)
    (hcont : ∀ q ∈ Θ x, ContinuousAt (fun p : ℝ × ℝ => D2 p.1 p.2) (q, q))
    (hpos : ∀ q ∈ Θ x, 0 < D2 q q) :
    ∀ q ∈ Θ x, ∃ ρ > 0, ∃ κ > 0, ∃ L : ℝ, ∀ θ v : ℝ, |θ - q| < ρ → |v - q| < ρ →
      κ * |v - θ| ≤ |rateD Fam x v θ| ∧ |rateD Fam x v θ| ≤ L * |v - θ| := by
  intro q hq
  set c := D2 q q with hc
  have hc0 : 0 < c := hpos q hq
  -- a box around (q,q) inside effDom, Θ, and the continuity neighbourhood
  have hqq : (q, q) ∈ effDom Fam x := hΘ.2.2 x x q hq q hq q (by simp)
  have hopen : IsOpen (effDom Fam x) := isOpen_interior
  have h1 : effDom Fam x ∈ 𝓝 (q, q) := hopen.mem_nhds hqq
  have h2 : {p : ℝ × ℝ | |D2 p.1 p.2 - c| < c / 2} ∈ 𝓝 (q, q) := by
    have := (hcont q hq).eventually (Metric.ball_mem_nhds c (by positivity : (0:ℝ) < c / 2))
    filter_upwards [this] with p hp
    simpa [Metric.mem_ball, Real.dist_eq] using hp
  have h3 : {p : ℝ × ℝ | p.2 ∈ Θ x} ∈ 𝓝 (q, q) :=
    (continuous_snd.tendsto (q, q)) ((hΘ.1 x).1.mem_nhds hq)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (Filter.inter_mem h1 h2) h3)
  refine ⟨ρ, hρ, c / 2, by positivity, 3 * c / 2, fun θ v hθ hv => ?_⟩
  -- every point of the box lies in the three sets
  have hbox : ∀ w : ℝ, |w - q| < ρ →
      (w, θ) ∈ effDom Fam x ∧ |D2 w θ - c| < c / 2 ∧ θ ∈ Θ x := by
    intro w hw
    have hmem : (w, θ) ∈ Metric.ball (q, q) ρ := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt hw hθ
    have := hball hmem
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hθΘ : θ ∈ Θ x := (hbox θ hθ).2.2
  have hzero : rateD Fam x θ θ = 0 :=
    rateD_self_eq_zero Fam x θ (hFam x θ) (hΘ.2.1 x θ hθΘ).1 (hΘ.2.1 x θ hθΘ).2
  -- derivative bounds on the segment between θ and v
  have hseg : ∀ w ∈ uIcc θ v, |w - q| < ρ := by
    intro w hw
    rcases le_total θ v with h | h
    · rw [uIcc_of_le h] at hw
      rw [abs_lt] at hθ hv ⊢
      constructor <;> linarith [hw.1, hw.2, hθ.1, hθ.2, hv.1, hv.2]
    · rw [uIcc_of_ge h] at hw
      rw [abs_lt] at hθ hv ⊢
      constructor <;> linarith [hw.1, hw.2, hθ.1, hθ.2, hv.1, hv.2]
  have hder : ∀ w ∈ uIcc θ v, HasDerivAt (fun t => rateD Fam x t θ) (D2 w θ) w := fun w hw =>
    hD2 θ hθΘ w (hbox w (hseg w hw)).1
  have hbd : ∀ w ∈ uIcc θ v, c / 2 < D2 w θ ∧ D2 w θ < 3 * c / 2 := by
    intro w hw
    have := (hbox w (hseg w hw)).2.1
    rw [abs_lt] at this
    constructor <;> linarith [this.1, this.2]
  rcases lt_trichotomy θ v with h | h | h
  · have hcont' : ContinuousOn (fun t => rateD Fam x t θ) (Icc θ v) := fun w hw =>
      (hder w (by rw [uIcc_of_le h.le]; exact hw)).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun t => rateD Fam x t θ)
      (fun w => D2 w θ) h hcont' (fun w hw => hder w (by rw [uIcc_of_le h.le]; exact Ioo_subset_Icc_self hw))
    have hb := hbd ξ (by rw [uIcc_of_le h.le]; exact Ioo_subset_Icc_self hξ)
    rw [hzero, sub_zero, eq_div_iff (sub_pos.2 h).ne'] at hξeq
    have hpos' : 0 < v - θ := sub_pos.2 h
    rw [abs_of_pos hpos', ← hξeq, abs_of_pos (by nlinarith)]
    constructor <;> nlinarith
  · subst h; simp [hzero]
  · have hcont' : ContinuousOn (fun t => rateD Fam x t θ) (Icc v θ) := fun w hw =>
      (hder w (by rw [uIcc_of_ge h.le]; exact hw)).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun t => rateD Fam x t θ)
      (fun w => D2 w θ) h hcont' (fun w hw => hder w (by rw [uIcc_of_ge h.le]; exact Ioo_subset_Icc_self hw))
    have hb := hbd ξ (by rw [uIcc_of_ge h.le]; exact Ioo_subset_Icc_self hξ)
    rw [hzero, zero_sub, eq_div_iff (sub_pos.2 h).ne'] at hξeq
    have hpos' : 0 < θ - v := sub_pos.2 h
    rw [abs_of_neg (by linarith : v - θ < 0)]
    have hD : rateD Fam x v θ = - (D2 ξ θ * (θ - v)) := by linarith
    rw [hD, abs_neg, abs_of_pos (by nlinarith)]
    constructor <;> nlinarith
