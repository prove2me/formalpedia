-- Prove2me | solution 1 for PointRedemption.eq_7
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T09:51:41.49702+00:00
-- url     : https://prove2.me/submissions/80e9c0b8-6d8e-4ec3-a5aa-9f155b4b4353

import Mathlib
import Definitions.hex_26.hex_ee.Def_PointRedemption_Model

open MeasureTheory ProbabilityTheory PointRedemption LariviereIGFR.Char

/-- Two-point form of a derivative at `u`. -/
def SD7 (H : ℝ → ℝ) (c u : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ a b : ℝ, u - δ < a → a ≤ b → b < u + δ →
    |H b - H a - c * (b - a)| ≤ ε * (b - a)

lemma SD7.hasDerivAt {H : ℝ → ℝ} {c u : ℝ} (h : SD7 H c u) : HasDerivAt H c u := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hH⟩ := h ε hε
  filter_upwards [Metric.ball_mem_nhds u hδ] with x hx
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
  simp only [Real.norm_eq_abs, smul_eq_mul]
  rcases le_total u x with hux | hxu
  · have := hH u x (by linarith) hux (by linarith)
    rw [abs_of_nonneg (by linarith : 0 ≤ x - u)]
    simpa [mul_comm] using this
  · have := hH x u (by linarith) hxu (by linarith)
    rw [abs_of_nonpos (by linarith : x - u ≤ 0)]
    calc |H x - H u - (x - u) * c| = |H u - H x - c * (u - x)| := by
          rw [← abs_neg]; ring_nf
      _ ≤ ε * (u - x) := this
      _ = ε * -(x - u) := by ring

lemma cdf_sub_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] {a b : ℝ} (hab : a ≤ b) :
    cdf μ b - cdf μ a = (μ (Set.Ioc a b)).toReal := by
  have h := (cdf μ).measure_Ioc a b
  rw [measure_cdf] at h
  rw [h, ENNReal.toReal_ofReal]
  exact sub_nonneg.mpr ((cdf μ).mono hab)

lemma sd7_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (φ : ℝ → ℝ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (φ x))) {u : ℝ}
    (hφ : ContinuousAt φ u) : SD7 (cdf μ) (φ u) u := by
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hφ ε hε
  refine ⟨δ, hδ, fun a b ha hab hb => ?_⟩
  rw [cdf_sub_eq μ hab]
  have hS : ∀ x ∈ Set.Ioc a b, φ u - ε ≤ φ x ∧ φ x ≤ φ u + ε := by
    intro x hx
    have : dist x u < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
    have := hball this
    rw [Real.dist_eq, abs_lt] at this
    constructor <;> linarith
  have hμS : μ (Set.Ioc a b) = ∫⁻ x in Set.Ioc a b, ENNReal.ofReal (φ x) := by
    rw [hμ, withDensity_apply _ measurableSet_Ioc]
  have hconst : ∀ c : ℝ, ∫⁻ _x in Set.Ioc a b, ENNReal.ofReal c = ENNReal.ofReal (c * (b - a)) := by
    intro c
    rw [setLIntegral_const, Real.volume_Ioc, ENNReal.ofReal_mul' (by linarith)]
  have hfin : μ (Set.Ioc a b) ≠ ⊤ := measure_ne_top _ _
  have hlo : (φ u - ε) * (b - a) ≤ (μ (Set.Ioc a b)).toReal := by
    rw [← ENNReal.ofReal_le_iff_le_toReal hfin, ← hconst, hμS]
    refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall ?_))
    intro x hx
    exact ENNReal.ofReal_le_ofReal (hS x hx).1
  have hup : (μ (Set.Ioc a b)).toReal ≤ (φ u + ε) * (b - a) := by
    refine ENNReal.toReal_le_of_le_ofReal ?_ ?_
    · exact mul_nonneg (by linarith [hφ0 u]) (by linarith)
    · rw [← hconst, hμS]
      refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall ?_))
      intro x hx
      exact ENNReal.ofReal_le_ofReal (hS x hx).2
  rw [abs_le]; constructor <;> nlinarith

lemma sd7_scale {H : ℝ → ℝ} {c u q : ℝ} (hq : 0 < q) (h : SD7 H c (u / q)) :
    SD7 (fun x => H (x / q)) (c / q) u := by
  intro ε hε
  obtain ⟨δ, hδ, hH⟩ := h (ε * q) (by positivity)
  refine ⟨δ * q, by positivity, fun a b ha hab hb => ?_⟩
  have h1 : u / q - δ < a / q := by
    rw [lt_div_iff₀ hq, sub_mul, div_mul_cancel₀ _ hq.ne']; linarith
  have h2 : b / q < u / q + δ := by
    rw [div_lt_iff₀ hq, add_mul, div_mul_cancel₀ _ hq.ne']; linarith
  have h3 : a / q ≤ b / q := div_le_div_of_nonneg_right hab hq.le
  have := hH _ _ h1 h3 h2
  have e1 : c / q * (b - a) = c * (b / q - a / q) := by field_simp
  have e2 : ε * q * (b / q - a / q) = ε * (b - a) := by field_simp
  simp only
  rw [e1, ← e2]; exact this

lemma Fbar_mem7 (P : Params) (x : ℝ) : 0 ≤ P.Fbar x ∧ P.Fbar x ≤ 1 := by
  have := P.μV_isProb
  unfold Params.Fbar survival
  constructor <;> linarith [cdf_nonneg P.μV x, cdf_le_one P.μV x]

lemma Fbar_anti7 (P : Params) : Antitone P.Fbar := by
  intro x y hxy
  unfold Params.Fbar survival
  linarith [(cdf P.μV).mono hxy]

lemma sd7_I (P : Params) {p c : ℝ} (hp : 0 < p) (hG : SD7 (fun x => P.G (x / P.q)) c p)
    (hF : ContinuousAt P.Fbar p) : SD7 P.I (P.Fbar p * c) p := by
  have := P.μΘ_isProb
  have hq := P.q_pos
  intro ε hε
  set ε3 := ε / (2 * (|c| + 1)) with hε3
  have hε3p : 0 < ε3 := by positivity
  obtain ⟨δ1, hδ1, h1⟩ := hG (ε / 2) (by positivity)
  obtain ⟨δ2, hδ2, h2⟩ := hG 1 one_pos
  obtain ⟨δ3, hδ3, h3⟩ := Metric.continuousAt_iff.mp hF ε3 hε3p
  refine ⟨min (min δ1 δ2) (min δ3 p), by positivity, fun a b ha hab hb => ?_⟩
  have hmin1 : min (min δ1 δ2) (min δ3 p) ≤ δ1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hmin2 : min (min δ1 δ2) (min δ3 p) ≤ δ2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hmin3 : min (min δ1 δ2) (min δ3 p) ≤ δ3 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hmin4 : min (min δ1 δ2) (min δ3 p) ≤ p := le_trans (min_le_right _ _) (min_le_right _ _)
  have ha0 : 0 < a := by linarith
  have hA : 0 ≤ a / P.q := by positivity
  have hAB : a / P.q ≤ b / P.q := div_le_div_of_nonneg_right hab hq.le
  set S := Set.Ioc (a / P.q) (b / P.q) with hS
  set ψ : ℝ → ℝ := fun x => P.Fbar (P.q * x) with hψ
  have hψm : Measurable ψ := (Fbar_anti7 P).measurable.comp (measurable_const.mul measurable_id)
  have hψi : ∀ T : Set ℝ, IntegrableOn ψ T P.μΘ := by
    intro T
    refine Measure.integrableOn_of_bounded (M := 1) (measure_ne_top _ _)
      hψm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(Fbar_mem7 P (P.q * x)).1, (Fbar_mem7 P (P.q * x)).2]
  have hsplit : P.I b - P.I a = ∫ x in S, ψ x ∂P.μΘ := by
    unfold Params.I
    have hU : Set.Icc 0 (b / P.q) = Set.Icc 0 (a / P.q) ∪ S :=
      (Set.Icc_union_Ioc_eq_Icc hA hAB).symm
    rw [hU, setIntegral_union (Set.disjoint_left.mpr fun x hx hy => absurd hx.2 (not_le.mpr hy.1)) measurableSet_Ioc (hψi _) (hψi _)]
    ring
  have hΔG : P.G (b / P.q) - P.G (a / P.q) = (P.μΘ S).toReal := cdf_sub_eq _ hAB
  have hdist : ∀ x, a ≤ x → x ≤ b → |P.Fbar x - P.Fbar p| < ε3 := by
    intro x hx1 hx2
    have := h3 (show dist x p < δ3 by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rwa [Real.dist_eq] at this
  have hbound : ∀ x ∈ S, ‖ψ x - P.Fbar p‖ ≤ ε3 := by
    intro x hx
    have hx1 : a < P.q * x := by
      have := hx.1; rw [div_lt_iff₀ hq] at this; linarith
    have hx2 : P.q * x ≤ b := by
      have := hx.2; rw [le_div_iff₀ hq] at this; linarith
    have ha' := hdist a le_rfl hab
    have hb' := hdist b hab le_rfl
    have m1 := Fbar_anti7 P hx1.le
    have m2 := Fbar_anti7 P hx2
    rw [Real.norm_eq_abs, abs_le] at *
    rw [abs_lt] at ha' hb'
    simp only [hψ]
    constructor <;> linarith [ha'.1, ha'.2, hb'.1, hb'.2]
  have hint : |∫ x in S, ψ x ∂P.μΘ - P.Fbar p * (P.μΘ S).toReal| ≤ ε3 * (P.μΘ S).toReal := by
    have e : ∫ x in S, ψ x ∂P.μΘ - P.Fbar p * (P.μΘ S).toReal =
        ∫ x in S, (ψ x - P.Fbar p) ∂P.μΘ := by
      rw [integral_sub (hψi S) (integrable_const _), setIntegral_const, smul_eq_mul,
        Measure.real, mul_comm]
    rw [e, ← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) hbound
  have g1 := h1 a b (by linarith) hab (by linarith)
  have g2 := h2 a b (by linarith) hab (by linarith)
  simp only at g1 g2
  rw [hΔG] at g1 g2
  rw [hsplit]
  set m := (P.μΘ S).toReal
  set X := ∫ x in S, ψ x ∂P.μΘ
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hF01 := Fbar_mem7 P p
  have hm : m ≤ (|c| + 1) * (b - a) := by
    rw [abs_le] at g2; nlinarith [le_abs_self c, neg_abs_le c]
  have key : ε3 * m ≤ ε / 2 * (b - a) := by
    calc ε3 * m ≤ ε3 * ((|c| + 1) * (b - a)) := mul_le_mul_of_nonneg_left hm hε3p.le
      _ = ε / 2 * (b - a) := by rw [hε3]; field_simp
  have hFg : |P.Fbar p * (m - c * (b - a))| ≤ ε / 2 * (b - a) := by
    rw [abs_mul, abs_of_nonneg hF01.1]
    calc P.Fbar p * |m - c * (b - a)| ≤ 1 * |m - c * (b - a)| :=
          mul_le_mul_of_nonneg_right hF01.2 (abs_nonneg _)
      _ ≤ ε / 2 * (b - a) := by rw [one_mul]; exact g1
  calc |X - P.Fbar p * c * (b - a)|
      = |(X - P.Fbar p * m) + P.Fbar p * (m - c * (b - a))| := by ring_nf
    _ ≤ |X - P.Fbar p * m| + |P.Fbar p * (m - c * (b - a))| := abs_add_le _ _
    _ ≤ ε * (b - a) := by linarith

theorem solution (P : Params) (t y : ℕ) (ht : 1 ≤ t) (hy : 1 ≤ y) (p : ℝ) (hp : 0 < p)
    (hf : ContinuousAt P.f p) (hg : ContinuousAt P.g (p / P.q)) :
    HasDerivAt (fun x => P.J t x y)
        (P.lam * P.βbar *
            ((-P.f p * P.Gbar (p / P.q) - P.Fbar p * P.g (p / P.q) / P.q) * (p - P.Δ (t - 1) y) +
              P.Fbar p * P.Gbar (p / P.q) +
              P.Fbar p * P.g (p / P.q) / P.q * (P.R - P.Δ (t - 1) y)) +
          P.lam * P.β * (-P.f p * (p - P.Δ (t - 1) y) + P.Fbar p)) p ∧
      (0 < P.Fbar p → 0 < 1 - P.βbar * P.G (p / P.q) →
        P.lam * P.βbar *
            ((-P.f p * P.Gbar (p / P.q) - P.Fbar p * P.g (p / P.q) / P.q) * (p - P.Δ (t - 1) y) +
              P.Fbar p * P.Gbar (p / P.q) +
              P.Fbar p * P.g (p / P.q) / P.q * (P.R - P.Δ (t - 1) y)) +
          P.lam * P.β * (-P.f p * (p - P.Δ (t - 1) y) + P.Fbar p) =
        P.lam * (1 - P.βbar * P.G (p / P.q)) * P.Fbar p *
          (1 - P.f p / P.Fbar p * (p - P.Δ (t - 1) y) -
            (P.βbar * P.g (p / P.q) / P.q) / (1 - P.βbar * P.G (p / P.q)) * (p - P.R))) := by
  have := P.μV_isProb
  have := P.μΘ_isProb
  have hq := P.q_pos
  have hF : HasDerivAt P.F (P.f p) p :=
    (sd7_cdf P.μV P.f P.f_nonneg P.μV_eq hf).hasDerivAt
  have hFb : HasDerivAt P.Fbar (-P.f p) p :=
    (((hasDerivAt_const p (1 : ℝ)).sub hF).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => rfl)
  have hGsd : SD7 (fun x => P.G (x / P.q)) (P.g (p / P.q) / P.q) p :=
    sd7_scale hq (sd7_cdf P.μΘ P.g P.g_nonneg P.μΘ_eq hg)
  have hI : HasDerivAt P.I (P.Fbar p * (P.g (p / P.q) / P.q)) p :=
    (sd7_I P hp hGsd hFb.continuousAt).hasDerivAt
  have hGb : HasDerivAt (fun x => P.Gbar (x / P.q)) (-(P.g (p / P.q) / P.q)) p :=
    (((hasDerivAt_const p (1 : ℝ)).sub hGsd.hasDerivAt).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => rfl)
  set a := P.V (t - 1) (y - 1)
  set w := P.V (t - 1) y
  have hFG := hFb.mul hGb
  have hB := ((hFG.mul ((hasDerivAt_id p).add_const a)).add (hI.mul_const (P.R + a))).add
    ((((hasDerivAt_const p (1 : ℝ)).sub hFG).sub hI).mul_const w)
  have hC := (hFb.mul ((hasDerivAt_id p).add_const a)).add (hF.mul_const w)
  have hJ := (((hasDerivAt_const p (P.lam * P.βbar)).mul hB).add
    ((hasDerivAt_const p (P.lam * P.β)).mul hC)).add_const ((1 - P.lam) * w)
  have hΔ : P.Δ (t - 1) y = w - a := rfl
  refine ⟨?_, fun h1 h2 => ?_⟩
  · refine (hJ.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    · rw [hΔ]; simp only [id, Pi.mul_apply]; ring
    · rfl
  · have hGb' : P.Gbar (p / P.q) = 1 - P.G (p / P.q) := rfl
    have hβ : P.β = 1 - P.βbar := rfl
    rw [hGb', hβ]
    field_simp
    ring
