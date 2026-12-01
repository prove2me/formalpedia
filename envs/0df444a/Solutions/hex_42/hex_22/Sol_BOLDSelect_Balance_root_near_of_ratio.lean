-- Prove2me | solution 1 for BOLDSelect.Balance.root_near_of_ratio
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T23:26:30.737469+00:00
-- url     : https://prove2.me/submissions/a045db17-d8a5-4e49-b2aa-b2c6c266ef1b

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory Filter Topology Set
open scoped ENNReal
open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (θ : ℕ → Fin M → ℝ) (x y : Fin M)
    (hne : μ x ≠ μ y) (hμx : μ x ∈ Ioo (a x) (b x)) (hμy : μ y ∈ Ioo (a y) (b y))
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 (μ x)))
    (hθy : Tendsto (fun n => θ n y) atTop (𝓝 (μ y))) (ε : ℝ) (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, ∀ (A B : ℕ) (u : ℝ), u ∈ uIcc (θ n x) (θ n y) →
      (A : ℝ) * rateD Fam x u (θ n x) + (B : ℝ) * rateD Fam y u (θ n y) = 0 →
      L * A ≤ B → 0 < B → |u - θ n y| ≤ ε := by
  set r := min (min ((μ x - a x) / 2) ((b x - μ x) / 2)) (min ((μ y - a y) / 2) ((b y - μ y) / 2))
  have hr1 : r ≤ (μ x - a x) / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hr2 : r ≤ (b x - μ x) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hr3 : r ≤ (μ y - a y) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr4 : r ≤ (b y - μ y) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hrpos : 0 < r := lt_min (lt_min (by linarith [hμx.1]) (by linarith [hμx.2]))
    (lt_min (by linarith [hμy.1]) (by linarith [hμy.2]))
  have hJx : Icc (μ x - r) (μ x + r) ⊆ Icc (a x) (b x) := fun v hv =>
    ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hJy : Icc (μ y - r) (μ y + r) ⊆ Icc (a y) (b y) := fun v hv =>
    ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hΘx : ∀ v ∈ Icc (μ x - r) (μ x + r), v ∈ Θ x := fun v hv => (hΘ.1 x).2.2.1 (hJx hv)
  have hΘy : ∀ v ∈ Icc (μ y - r) (μ y + r), v ∈ Θ y := fun v hv => (hΘ.1 y).2.2.1 (hJy hv)
  set lo := min (μ x) (μ y) - r
  set hi := max (μ x) (μ y) + r
  have hlo : lo ∈ Θ x ∨ lo ∈ Θ y := by
    rcases le_total (μ x) (μ y) with h | h
    · left; apply hΘx; simp only [lo, min_eq_left h]; constructor <;> linarith
    · right; apply hΘy; simp only [lo, min_eq_right h]; constructor <;> linarith
  have hhi : hi ∈ Θ x ∨ hi ∈ Θ y := by
    rcases le_total (μ x) (μ y) with h | h
    · right; apply hΘy; simp only [hi, max_eq_right h]; constructor <;> linarith
    · left; apply hΘx; simp only [hi, max_eq_left h]; constructor <;> linarith
  -- the compact set on which `D_x` is bounded
  have hdomK : ∀ p ∈ Icc lo hi ×ˢ Icc (μ x - r) (μ x + r), p ∈ effDom Fam x := by
    rintro ⟨u, t⟩ ⟨hu, ht⟩
    have htΘ := hΘx t ht
    have htlo : lo ≤ t := by
      simp only [lo]; linarith [min_le_left (μ x) (μ y), ht.1]
    have hthi : t ≤ hi := by
      simp only [hi]; linarith [le_max_left (μ x) (μ y), ht.2]
    have key : ∀ e, (e ∈ Θ x ∨ e ∈ Θ y) → u ∈ uIcc t e → (u, t) ∈ effDom Fam x := by
      intro e he hue
      rcases he with he | he
      · exact hΘ.2.2 x x t htΘ e he u hue
      · exact hΘ.2.2 x y t htΘ e he u hue
    rcases le_total u t with h | h
    · exact key lo hlo (by rw [uIcc_comm, uIcc_of_le htlo]; exact ⟨hu.1, h⟩)
    · exact key hi hhi (by rw [uIcc_of_le hthi]; exact ⟨h, hu.2⟩)
  have hcont : ContinuousOn (fun p : ℝ × ℝ => rateD Fam x p.1 p.2)
      (Icc lo hi ×ˢ Icc (μ x - r) (μ x + r)) := by
    intro p hp
    exact ((hA2 x).1 p.2 (hJx hp.2) p.1 (hdomK p hp)).2.continuousWithinAt
  obtain ⟨Cx, hCx⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
  obtain ⟨c, hc, h1⟩ := hA1 y ε hε
  refine ⟨(|Cx| + 1) / c, by positivity, ?_⟩
  have ex : ∀ᶠ n in atTop, θ n x ∈ Icc (μ x - r) (μ x + r) :=
    hθx (Icc_mem_nhds (by linarith) (by linarith))
  have ey : ∀ᶠ n in atTop, θ n y ∈ Icc (μ y - r) (μ y + r) :=
    hθy (Icc_mem_nhds (by linarith) (by linarith))
  filter_upwards [ex, ey] with n hnx hny
  intro A B u hu heq hL hB
  by_contra hfar
  push Not at hfar
  have f1 : lo ≤ θ n x := by
    have := min_le_left (μ x) (μ y); simp only [lo]; linarith [hnx.1]
  have f2 : lo ≤ θ n y := by
    have := min_le_right (μ x) (μ y); simp only [lo]; linarith [hny.1]
  have f3 : θ n x ≤ hi := by
    have := le_max_left (μ x) (μ y); simp only [hi]; linarith [hnx.2]
  have f4 : θ n y ≤ hi := by
    have := le_max_right (μ x) (μ y); simp only [hi]; linarith [hny.2]
  have hu' : u ∈ Icc lo hi := by
    rcases mem_uIcc.1 hu with h | h
    · exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hbx : |rateD Fam x u (θ n x)| ≤ |Cx| := by
    have := hCx (u, θ n x) ⟨hu', hnx⟩
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_abs_self _)
  have hdy : (u, θ n y) ∈ effDom Fam y :=
    hΘ.2.2 y x (θ n y) (hΘy _ hny) (θ n x) (hΘx _ hnx) u (by rwa [uIcc_comm])
  have hcy := (h1 (θ n y) (hJy hny) u hfar).2 hdy
  have habs : (B : ℝ) * |rateD Fam y u (θ n y)| = (A : ℝ) * |rateD Fam x u (θ n x)| := by
    have e : (B : ℝ) * rateD Fam y u (θ n y) = -((A : ℝ) * rateD Fam x u (θ n x)) := by linarith
    have := congrArg abs e
    rwa [abs_mul, abs_neg, abs_mul, Nat.abs_cast, Nat.abs_cast] at this
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hLc : (|Cx| + 1) / c * c = |Cx| + 1 := div_mul_cancel₀ _ hc.ne'
  have e1 : (B : ℝ) * c ≤ B * |rateD Fam y u (θ n y)| := mul_le_mul_of_nonneg_left hcy hB0.le
  have e2 : (A : ℝ) * |rateD Fam x u (θ n x)| ≤ A * |Cx| := mul_le_mul_of_nonneg_left hbx hA0
  have e3 : (|Cx| + 1) / c * A * c ≤ B * c := mul_le_mul_of_nonneg_right hL hc.le
  have e4 : (|Cx| + 1) / c * A * c = (|Cx| + 1) * A := by rw [mul_right_comm, hLc]
  nlinarith [abs_nonneg Cx]

