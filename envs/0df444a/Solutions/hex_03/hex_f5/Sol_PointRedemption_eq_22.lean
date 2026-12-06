-- Prove2me | solution 1 for PointRedemption.eq_22
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T19:01:44.247899+00:00
-- url     : https://prove2.me/submissions/874467fa-894a-4c0f-9a3f-d1e6b5aa77f0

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

open Set Filter Topology

lemma pr22_Fbar_mem (P : Params) (x : ℝ) : 0 ≤ P.Fbar x ∧ P.Fbar x ≤ 1 := by
  have := P.μV_isProb
  unfold Params.Fbar survival
  constructor <;> linarith [cdf_nonneg P.μV x, cdf_le_one P.μV x]

lemma pr22_Fbar_anti (P : Params) : Antitone P.Fbar := by
  intro x y hxy
  unfold Params.Fbar survival
  linarith [(cdf P.μV).mono hxy]

lemma pr22_cdf_cont (P : Params) : Continuous (cdf P.μV) := by
  have := P.μV_isProb
  refine continuous_iff_continuousAt.2 fun x => ?_
  rw [continuousAt_iff_continuous_left_right]
  refine ⟨?_, (cdf P.μV).right_continuous x⟩
  rw [← continuousWithinAt_Iio_iff_Iic, (monotone_cdf P.μV).continuousWithinAt_Iio_iff_leftLim_eq]
  have h1 : P.μV {x} = 0 := by
    rw [P.μV_eq, withDensity_apply _ (measurableSet_singleton x)]
    simp
  have h2 := (cdf P.μV).measure_singleton x
  rw [measure_cdf, h1] at h2
  have h3 : Function.leftLim (cdf P.μV) x ≤ cdf P.μV x := (monotone_cdf P.μV).leftLim_le le_rfl
  have : cdf P.μV x - Function.leftLim (cdf P.μV) x ≤ 0 := ENNReal.ofReal_eq_zero.1 h2.symm
  linarith

lemma pr22_Fbar_cont (P : Params) : Continuous P.Fbar := by
  unfold Params.Fbar survival
  exact continuous_const.sub (pr22_cdf_cont P)

lemma pr22_I_nonneg (P : Params) (p : ℝ) : 0 ≤ P.I p :=
  setIntegral_nonneg measurableSet_Icc (fun _ _ => (pr22_Fbar_mem P _).1)

lemma pr22_I_le (P : Params) (p : ℝ) : P.I p ≤ P.G (p / P.q) := by
  have := P.μΘ_isProb
  have h := norm_setIntegral_le_of_norm_le_const (μ := P.μΘ) (s := Icc 0 (p / P.q))
    (f := fun x => P.Fbar (P.q * x)) (C := 1) (measure_lt_top _ _) (fun x _ => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(pr22_Fbar_mem P (P.q * x)).1, (pr22_Fbar_mem P (P.q * x)).2])
  have h2 : P.μΘ.real (Icc 0 (p / P.q)) ≤ P.μΘ.real (Iic (p / P.q)) :=
    measureReal_mono Icc_subset_Iic_self
  have h3 : P.G (p / P.q) = P.μΘ.real (Iic (p / P.q)) := cdf_eq_real _ _
  unfold Params.I
  rw [h3]
  linarith [le_abs_self (∫ x in Icc 0 (p / P.q), P.Fbar (P.q * x) ∂P.μΘ),
    (Real.norm_eq_abs _ ▸ h : |∫ x in Icc 0 (p / P.q), P.Fbar (P.q * x) ∂P.μΘ| ≤ 1 * _)]

/-- Weight on `W(y-1)` in `Jstep`. -/
noncomputable def pr22c (P : Params) (p : ℝ) : ℝ :=
  P.βbar * (P.Fbar p * P.Gbar (p / P.q) + P.I p) + P.β * P.Fbar p

noncomputable def pr22ψ (P : Params) (p : ℝ) : ℝ :=
  P.βbar * (P.Fbar p * P.Gbar (p / P.q) * p + P.I p * P.R) + P.β * (P.Fbar p * p)

lemma pr22c_mem (P : Params) (p : ℝ) : 0 ≤ pr22c P p ∧ pr22c P p ≤ 1 := by
  have := P.μΘ_isProb
  have hF := pr22_Fbar_mem P p
  have hG0 : 0 ≤ P.Gbar (p / P.q) := by
    unfold Params.Gbar survival; linarith [cdf_le_one P.μΘ (p / P.q)]
  have hGG : P.Gbar (p / P.q) = 1 - P.G (p / P.q) := rfl
  have hI0 := pr22_I_nonneg P p
  have hI1 := pr22_I_le P p
  have hb0 := P.βbar_nonneg
  have hb1 := P.βbar_le_one
  have hβ : P.β = 1 - P.βbar := rfl
  unfold pr22c
  rw [hβ]
  have hA : P.Fbar p * P.Gbar (p / P.q) ≤ P.Gbar (p / P.q) := by nlinarith
  constructor
  · have := mul_nonneg hF.1 hG0
    nlinarith
  · nlinarith

lemma pr22_Jstep (P : Params) (W : ℕ → ℝ) (p : ℝ) (y : ℕ) :
    P.Jstep W p y = (1 - P.lam * pr22c P p) * W y + P.lam * pr22c P p * W (y - 1) +
      P.lam * pr22ψ P p := by
  have hF : P.F p = 1 - P.Fbar p := by simp [Params.F, Params.Fbar, survival]
  have hβ : P.β = 1 - P.βbar := rfl
  unfold Params.Jstep pr22c pr22ψ
  rw [hF, hβ]
  ring

lemma pr22_iSup_le {f g : Ici (0 : ℝ) → ℝ} (K : ℝ) (h1 : ∀ x, f x ≤ g x)
    (h2 : ∀ x, g x ≤ f x + K) : ⨆ x, f x ≤ ⨆ x, g x := by
  have : Nonempty (Ici (0 : ℝ)) := ⟨⟨0, mem_Ici.2 le_rfl⟩⟩
  by_cases hg : BddAbove (range g)
  · exact ciSup_mono hg h1
  · have hf : ¬ BddAbove (range f) := by
      rintro ⟨M, hM⟩
      exact hg ⟨M + K, by
        rintro _ ⟨x, rfl⟩
        linarith [h2 x, hM ⟨x, rfl⟩]⟩
    rw [Real.iSup_of_not_bddAbove hf, Real.iSup_of_not_bddAbove hg]

lemma pr22_V_zero (P : Params) (s : ℕ) : P.V s 0 = 0 := by
  cases s <;> rfl

lemma pr22_V_mono (P : Params) : ∀ s y, P.V s y ≤ P.V s (y + 1) := by
  intro s
  induction s with
  | zero => intro y; simp [Params.V]
  | succ k ih =>
    have hlam := P.lam_pos
    have hlam1 := P.lam_lt_one
    have hW0 := pr22_V_zero P k
    intro y
    cases y with
    | zero =>
      rw [pr22_V_zero]
      show (0 : ℝ) ≤ ⨆ p : Ici (0 : ℝ), P.Jstep (P.V k) (p : ℝ) (0 + 1)
      by_cases hb : BddAbove (range fun p : Ici (0 : ℝ) => P.Jstep (P.V k) (p : ℝ) (0 + 1))
      · refine le_ciSup_of_le hb ⟨0, mem_Ici.2 le_rfl⟩ ?_
        rw [pr22_Jstep]
        have hc := pr22c_mem P 0
        have h1 : 0 ≤ P.V k 1 := by have := ih 0; rw [hW0] at this; exact this
        have hψ : 0 ≤ pr22ψ P 0 := by
          unfold pr22ψ
          have := mul_nonneg (pr22_I_nonneg P 0) P.R_nonneg
          have := P.βbar_nonneg
          simp only [mul_zero, zero_add]
          positivity
        simp only [Nat.zero_add, Nat.sub_self, hW0]
        have : 0 ≤ 1 - P.lam * pr22c P 0 := by nlinarith
        have := mul_nonneg this h1
        have := mul_nonneg hlam.le hψ
        simp only [ge_iff_le] at *
        nlinarith
      · rw [Real.iSup_of_not_bddAbove hb]
    | succ y =>
      show (⨆ p : Ici (0 : ℝ), P.Jstep (P.V k) (p : ℝ) (y + 1)) ≤
        ⨆ p : Ici (0 : ℝ), P.Jstep (P.V k) (p : ℝ) (y + 1 + 1)
      have a1 := ih y
      have a2 := ih (y + 1)
      refine pr22_iSup_le ((P.V k (y + 2) - P.V k (y + 1)) + (P.V k (y + 1) - P.V k y))
        (fun p => ?_) (fun p => ?_)
      all_goals
        rw [pr22_Jstep, pr22_Jstep]
        simp only [Nat.add_sub_cancel]
        have hc := pr22c_mem P p
        have e1 : 0 ≤ 1 - P.lam * pr22c P p := by nlinarith
        have e2 : 0 ≤ P.lam * pr22c P p := mul_nonneg hlam.le hc.1
        have e3 : 1 - P.lam * pr22c P p ≤ 1 := by linarith
        have e4 : P.lam * pr22c P p ≤ 1 := by nlinarith
      · nlinarith [mul_nonneg e1 (sub_nonneg.2 a2), mul_nonneg e2 (sub_nonneg.2 a1)]
      · nlinarith [mul_le_mul_of_nonneg_right e3 (sub_nonneg.2 a2),
          mul_le_mul_of_nonneg_right e4 (sub_nonneg.2 a1)]

lemma pr22_Δ_nonneg (P : Params) (s y : ℕ) (hy : 1 ≤ y) : 0 ≤ P.Δ s y := by
  obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
  have := pr22_V_mono P s z
  unfold Params.Δ
  simp only [Nat.add_sub_cancel]
  linarith

lemma pr22_Fbar_deriv (P : Params) (hreg : P.RegF) {p : ℝ} (hp : 0 < p) (hF : 0 < P.Fbar p) :
    HasDerivAt P.Fbar (-P.f p) p := by
  have := P.μV_isProb
  have hcdf : HasDerivAt (fun x => cdf P.μV x) (P.f p) p :=
    (sd7_cdf P.μV P.f P.f_nonneg P.μV_eq (hreg p hp hF).continuousAt).hasDerivAt
  exact (((hasDerivAt_const p (1 : ℝ)).sub hcdf).congr_deriv (by ring)).congr_of_eventuallyEq
    (Eventually.of_forall fun x => rfl)

/-- IFR: the hazard `f/F̄` is monotone where `F̄ > 0`. -/
lemma pr22_haz_mono (P : Params) (hF : IsIFR P.μV P.f) {x z : ℝ} (hxz : x ≤ z)
    (hz : 0 < P.Fbar z) : P.f x / P.Fbar x ≤ P.f z / P.Fbar z := by
  have hx : 0 < P.Fbar x := lt_of_lt_of_le hz (pr22_Fbar_anti P hxz)
  have mx : x ∈ {ξ | cdf P.μV ξ < 1} := by
    show cdf P.μV x < 1
    have : P.Fbar x = 1 - cdf P.μV x := rfl
    linarith
  have mz : z ∈ {ξ | cdf P.μV ξ < 1} := by
    show cdf P.μV z < 1
    have : P.Fbar z = 1 - cdf P.μV z := rfl
    linarith
  exact hF mx mz hxz

section main

variable (P : Params) (D : ℝ)

/-- The blackout margin `φ(p) = F̄(p)(p − Δ)`. -/
noncomputable def pr22φ (p : ℝ) : ℝ := P.Fbar p * (p - D)

noncomputable def pr22φ' (p : ℝ) : ℝ := -P.f p * (p - D) + P.Fbar p

lemma pr22φ_cont : Continuous (pr22φ P D) :=
  (pr22_Fbar_cont P).mul (continuous_id.sub continuous_const)

lemma pr22φ_deriv (hreg : P.RegF) {p : ℝ} (hp : 0 < p) (hF : 0 < P.Fbar p) :
    HasDerivAt (pr22φ P D) (pr22φ' P D p) p := by
  have := (pr22_Fbar_deriv P hreg hp hF).mul ((hasDerivAt_id p).sub_const D)
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => rfl)
  unfold pr22φ'
  simp

/-- Mean value theorem on `[a, b] ⊆ (Δ, sup{F̄ > 0})`. -/
lemma pr22_mvt (hreg : P.RegF) (hD : 0 ≤ D) {a b : ℝ} (ha : D < a) (hab : a < b)
    (hb : 0 < P.Fbar b) : ∃ ξ ∈ Ioo a b, D < ξ ∧ 0 < P.Fbar ξ ∧
      pr22φ' P D ξ = (pr22φ P D b - pr22φ P D a) / (b - a) := by
  obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope (pr22φ P D) (pr22φ' P D) hab
    (pr22φ_cont P D).continuousOn (fun ξ hξ => pr22φ_deriv P D hreg (by linarith [hξ.1])
      (lt_of_lt_of_le hb (pr22_Fbar_anti P hξ.2.le)))
  exact ⟨ξ, hξ, by linarith [hξ.1], lt_of_lt_of_le hb (pr22_Fbar_anti P hξ.2.le), h⟩

/-- Past a point where `h(p)(p − Δ) ≥ 1`, the margin strictly falls. -/
lemma pr22_decr (hF : IsIFR P.μV P.f) (hreg : P.RegF) (hD : 0 ≤ D) {p1 : ℝ} (h1 : D < p1)
    (hF1 : 0 < P.Fbar p1) (hk : 1 ≤ P.f p1 / P.Fbar p1 * (p1 - D)) {x : ℝ} (hx : p1 < x) :
    pr22φ P D x < pr22φ P D p1 := by
  have hφ1 : 0 < pr22φ P D p1 := mul_pos hF1 (by linarith)
  rcases (pr22_Fbar_mem P x).1.lt_or_eq with hFx | hFx
  · obtain ⟨ξ, hξ, hDξ, hFξ, h⟩ := pr22_mvt P D hreg hD h1 hx hFx
    have hm := pr22_haz_mono P hF hξ.1.le hFξ
    have hpos : 0 < P.f p1 / P.Fbar p1 := by
      by_contra hc
      push Not at hc
      nlinarith
    have hk2 : 1 < P.f ξ / P.Fbar ξ * (ξ - D) := by
      calc 1 ≤ P.f p1 / P.Fbar p1 * (p1 - D) := hk
        _ < P.f p1 / P.Fbar p1 * (ξ - D) := by
          apply mul_lt_mul_of_pos_left _ hpos; linarith [hξ.1]
        _ ≤ P.f ξ / P.Fbar ξ * (ξ - D) := by
          apply mul_le_mul_of_nonneg_right hm; linarith
    have hneg : pr22φ' P D ξ < 0 := by
      unfold pr22φ'
      rw [div_mul_eq_mul_div, lt_div_iff₀ hFξ] at hk2
      linarith
    rw [h] at hneg
    have := (div_neg_iff.1 hneg)
    rcases this with ⟨_, h2⟩ | ⟨h2, _⟩
    · linarith
    · linarith
  · have : pr22φ P D x = 0 := by unfold pr22φ; rw [← hFx]; ring
    linarith

lemma pr22_exists_pos (hΔ : 0 < P.Fbar D) : ∃ p1, D < p1 ∧ 0 < P.Fbar p1 := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (pr22_Fbar_cont P).continuousAt _ hΔ
  refine ⟨D + δ / 2, by linarith, ?_⟩
  have := h (show dist (D + δ / 2) D < δ by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq, abs_lt] at this
  linarith [this.1]

/-- Some price past `Δ` with `F̄ > 0` has `h(p)(p − Δ) ≥ 1`. -/
lemma pr22_exists_root (hF : IsIFR P.μV P.f) (hreg : P.RegF) (hD : 0 ≤ D)
    (hΔ : 0 < P.Fbar D) :
    ∃ p2, D < p2 ∧ 0 < P.Fbar p2 ∧ 1 ≤ P.f p2 / P.Fbar p2 * (p2 - D) := by
  by_contra H
  push Not at H
  have hinc : ∀ ξ, D < ξ → 0 < P.Fbar ξ → 0 < pr22φ' P D ξ := by
    intro ξ h1 h2
    have := H ξ h1 h2
    unfold pr22φ'
    rw [div_mul_eq_mul_div, div_lt_iff₀ h2] at this
    linarith
  obtain ⟨p1, hp1, hF1⟩ := pr22_exists_pos P D hΔ
  have hφ1 : 0 < pr22φ P D p1 := mul_pos hF1 (by linarith)
  have hup : ∀ x, p1 < x → 0 < P.Fbar x → pr22φ P D p1 < pr22φ P D x := by
    intro x hx hFx
    obtain ⟨ξ, _, hDξ, hFξ, h⟩ := pr22_mvt P D hreg hD hp1 hx hFx
    have := hinc ξ hDξ hFξ
    rw [h, lt_div_iff₀ (by linarith)] at this
    linarith
  have hA : ∀ x, p1 ≤ x → 0 < P.Fbar x := by
    intro x hx
    by_contra hc
    have hFx : P.Fbar x = 0 := le_antisymm (not_lt.1 hc) (pr22_Fbar_mem P x).1
    have hφx : pr22φ P D x = 0 := by unfold pr22φ; rw [hFx]; ring
    have hmem : pr22φ P D p1 / 2 ∈ Icc (pr22φ P D x) (pr22φ P D p1) := by
      rw [hφx]; constructor <;> linarith
    obtain ⟨z, hz, hz2⟩ := intermediate_value_Icc' hx (pr22φ_cont P D).continuousOn hmem
    have hzD : D < z := by linarith [hz.1]
    have hFz : 0 < P.Fbar z := by
      have h3 : 0 < P.Fbar z * (z - D) := by
        have e : P.Fbar z * (z - D) = pr22φ P D z := rfl
        rw [e, hz2]; linarith
      by_contra hc
      push Not at hc
      nlinarith [(pr22_Fbar_mem P z).1]
    rcases hz.1.lt_or_eq with hlt | heq
    · have := hup z hlt hFz
      linarith
    · rw [← heq] at hz2; linarith
  have hB : ∀ x, p1 ≤ x → P.f x = 0 := by
    intro x hx
    by_contra hc
    have hfx : 0 < P.f x := lt_of_le_of_ne (P.f_nonneg x) (Ne.symm hc)
    have hFx := hA x hx
    have hh : 0 < P.f x / P.Fbar x := div_pos hfx hFx
    have hx' : x < x + 1 / (P.f x / P.Fbar x) := by have := one_div_pos.2 hh; linarith
    set x' := x + 1 / (P.f x / P.Fbar x) with hx'def
    have hFx' := hA x' (by linarith)
    have hm := pr22_haz_mono P hF hx'.le hFx'
    have := H x' (by linarith) hFx'
    have e : P.f x / P.Fbar x * (x' - D) = P.f x / P.Fbar x * (x - D) + 1 := by
      rw [hx'def]; field_simp; ring
    have : 0 ≤ P.f x / P.Fbar x * (x - D) := mul_nonneg hh.le (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hm (show 0 ≤ x' - D by linarith)]
  have hC : ∀ x, p1 ≤ x → P.Fbar x = P.Fbar p1 := by
    intro x hx
    rcases hx.lt_or_eq with hlt | heq
    · obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope P.Fbar (fun ξ => -P.f ξ) hlt
        (pr22_Fbar_cont P).continuousOn (fun ξ hξ => pr22_Fbar_deriv P hreg
          (by linarith [hξ.1]) (hA ξ hξ.1.le))
      rw [hB ξ hξ.1.le, neg_zero, eq_comm, div_eq_zero_iff] at h
      rcases h with h | h
      · linarith
      · linarith
    · rw [heq]
  have := P.μV_isProb
  have hT : Tendsto P.Fbar atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atTop P.μV)
    simp only [sub_self] at this
    exact this
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hT.eventually (gt_mem_nhds hF1))
  have h1 := hN (max N p1) (le_max_left _ _)
  rw [hC _ (le_max_right _ _)] at h1
  linarith

/-- First-order condition at any global maximizer of `φ`. -/
lemma pr22_foc (hreg : P.RegF) (hD : 0 ≤ D) (hΔ : 0 < P.Fbar D) {pc : ℝ}
    (hpc : ∀ x, pr22φ P D x ≤ pr22φ P D pc) :
    D < pc ∧ 0 < P.Fbar pc ∧ 1 - P.f pc / P.Fbar pc * (pc - D) = 0 := by
  obtain ⟨p1, hp1, hF1⟩ := pr22_exists_pos P D hΔ
  have hφ : 0 < pr22φ P D pc := lt_of_lt_of_le (mul_pos hF1 (by linarith)) (hpc p1)
  unfold pr22φ at hφ
  have hF0 := (pr22_Fbar_mem P pc).1
  have hFpc : 0 < P.Fbar pc := by
    rcases hF0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hφ; simp at hφ
  have hDpc : D < pc := by
    by_contra hc; push Not at hc
    nlinarith
  refine ⟨hDpc, hFpc, ?_⟩
  have hmax : IsLocalMax (pr22φ P D) pc :=
    IsMaxOn.isLocalMax (s := univ) (fun x _ => hpc x) univ_mem
  have h0 := hmax.hasDerivAt_eq_zero (pr22φ_deriv P D hreg (by linarith) hFpc)
  unfold pr22φ' at h0
  field_simp
  linarith

end main

theorem solution (P : Params) (hF : IsIFR P.μV P.f) (hreg : P.RegF)
    (t y : ℕ) (ht : 1 ≤ t) (hy : 1 ≤ y) (hΔ : 0 < P.Fbar (P.Δ (t - 1) y)) :
    (∃! pc : ℝ, IsMaxOn (fun x => P.Jc t x y) Set.univ pc) ∧
      ∀ pc : ℝ, IsMaxOn (fun x => P.Jc t x y) Set.univ pc →
        P.Δ (t - 1) y < pc ∧ 0 < P.Fbar pc ∧
          1 - P.f pc / P.Fbar pc * (pc - P.Δ (t - 1) y) = 0 := by
  set D := P.Δ (t - 1) y with hDdef
  have hD : 0 ≤ D := pr22_Δ_nonneg P (t - 1) y hy
  have hlam := P.lam_pos
  have hJc : ∀ x, P.Jc t x y = P.V (t - 1) y + P.lam * pr22φ P D x := by
    intro x
    simp only [Params.Jc, pr22φ, hDdef, Params.Δ]
    ring
  have hiff : ∀ pc, IsMaxOn (fun x => P.Jc t x y) univ pc ↔
      ∀ x, pr22φ P D x ≤ pr22φ P D pc := by
    intro pc
    rw [isMaxOn_univ_iff]
    simp only [hJc]
    constructor
    · intro h x
      have := h x
      nlinarith
    · intro h x
      have := mul_le_mul_of_nonneg_left (h x) hlam.le
      linarith
  have hfoc : ∀ pc, IsMaxOn (fun x => P.Jc t x y) univ pc →
      D < pc ∧ 0 < P.Fbar pc ∧ 1 - P.f pc / P.Fbar pc * (pc - D) = 0 :=
    fun pc h => pr22_foc P D hreg hD hΔ ((hiff pc).1 h)
  refine ⟨?_, hfoc⟩
  obtain ⟨p2, hp2, hF2, hk2⟩ := pr22_exists_root P D hF hreg hD hΔ
  obtain ⟨r, hr, hrmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hp2.le)
    (pr22φ_cont P D).continuousOn
  have hφD : pr22φ P D D = 0 := by unfold pr22φ; ring
  have hglob : ∀ x, pr22φ P D x ≤ pr22φ P D r := by
    intro x
    have h0 : 0 ≤ pr22φ P D r := hφD ▸ isMaxOn_iff.1 hrmax _ (left_mem_Icc.2 hp2.le)
    rcases le_or_gt x D with hx | hx
    · have : pr22φ P D x ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (pr22_Fbar_mem P x).1 (by linarith)
      linarith
    rcases le_or_gt x p2 with hx2 | hx2
    · exact isMaxOn_iff.1 hrmax _ ⟨hx.le, hx2⟩
    · have := pr22_decr P D hF hreg hD hp2 hF2 hk2 hx2
      linarith [isMaxOn_iff.1 hrmax _ (right_mem_Icc.2 hp2.le)]
  refine ⟨r, (hiff r).2 hglob, fun p hp => ?_⟩
  have hrM : IsMaxOn (fun x => P.Jc t x y) univ r := (hiff r).2 hglob
  obtain ⟨hDp, hFp, hkp⟩ := hfoc p hp
  obtain ⟨hDr, hFr, hkr⟩ := hfoc r hrM
  have hpm := (hiff p).1 hp
  rcases lt_trichotomy p r with h | h | h
  · have := pr22_decr P D hF hreg hD hDp hFp (by linarith) h
    linarith [hglob p]
  · exact h
  · have := pr22_decr P D hF hreg hD hDr hFr (by linarith) h
    linarith [hpm r]
