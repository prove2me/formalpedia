-- Prove2me | solution 1 for RefractedLevy2010.Bridges.pathwiseUniqueness
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:14:57.788792+00:00
-- url     : https://prove2.me/submissions/532efc42-2d74-4ea1-9f00-6cd52366f9f1

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set

private theorem barrierUpper (c : ℝ → ℝ) (hc : Continuous c) (hc0 : c 0 = 0)
    (T ε : ℝ) (_hT : 0 ≤ T) (hε : 0 ≤ ε)
    (hdec : ∀ r t, 0 ≤ r → r ≤ t → t ≤ T →
      (∀ s ∈ Icc r t, ε ≤ c s) → c t ≤ c r) :
    ∀ t ∈ Icc (0 : ℝ) T, c t ≤ ε := by
  intro t ht
  by_contra! hb
  have hh : ε ∈ Icc (c 0) (c t) := ⟨by simpa only [hc0] using hε, hb.le⟩
  obtain ⟨r₀, hr₀, her₀⟩ := intermediate_value_Icc ht.1 hc.continuousOn hh
  let E : Set ℝ := Icc (0 : ℝ) t ∩ c ⁻¹' {ε}
  have hcompact : IsCompact E :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  obtain ⟨r, hr⟩ :=
    hcompact.exists_isGreatest ⟨r₀, hr₀, her₀⟩
  have hrange : r ∈ Icc (0 : ℝ) t := hr.1.1
  have hcr : c r = ε := hr.1.2
  have hge : ∀ s ∈ Icc r t, ε ≤ c s := by
    intro s hs
    by_contra! hcs
    obtain ⟨v, hv, hcv⟩ :=
      intermediate_value_Icc hs.2 hc.continuousOn (show ε ∈ Icc (c s) (c t)
        from ⟨hcs.le, hb.le⟩)
    have hvr : v ≤ r := hr.2 ⟨⟨hrange.1.trans (hs.1.trans hv.1), hv.2⟩, hcv⟩
    have heq : s = r := le_antisymm (hv.1.trans hvr) hs.1
    exact hcs.ne (by simpa only [heq] using hcr)
  have hd := hdec r t hrange.1 hrange.2 ht.2 hge
  exact hb.not_ge (by simpa only [hcr] using hd)

private theorem upperBound
    (f g u v rate : ℝ → ℝ) (hRate : Monotone rate)
    (δ T ε : ℝ) (hδ : 0 ≤ δ) (hT : 0 ≤ T) (hε : 0 ≤ ε)
    (huI : ∀ a b, IntervalIntegrable (fun s => rate (u s)) volume a b)
    (hvI : ∀ a b, IntervalIntegrable (fun s => rate (v s)) volume a b)
    (hu : ∀ t ∈ Icc (0 : ℝ) T, u t = f t - δ * ∫ s in (0 : ℝ)..t, rate (u s))
    (hv : ∀ t ∈ Icc (0 : ℝ) T, v t = g t - δ * ∫ s in (0 : ℝ)..t, rate (v s))
    (hfg : ∀ t ∈ Icc (0 : ℝ) T, |f t - g t| ≤ ε) :
    ∀ t ∈ Icc (0 : ℝ) T, u t - v t ≤ 2 * ε := by
  let c : ℝ → ℝ := fun t =>
    δ * ((∫ s in (0 : ℝ)..t, rate (v s)) - ∫ s in (0 : ℝ)..t, rate (u s))
  have hc : Continuous c := continuous_const.mul
    ((intervalIntegral.continuous_primitive hvI 0).sub
      (intervalIntegral.continuous_primitive huI 0))
  have hc0 : c 0 = 0 := by simp [c]
  have hdiff : ∀ t ∈ Icc (0 : ℝ) T, u t - v t = f t - g t + c t := by
    intro t ht
    rw [hu t ht, hv t ht]
    dsimp [c]
    ring
  have hdec : ∀ r t, 0 ≤ r → r ≤ t → t ≤ T →
      (∀ s ∈ Icc r t, ε ≤ c s) → c t ≤ c r := by
    intro r t hr hrt ht hge
    have hmono : ∀ s ∈ Icc r t, rate (v s) ≤ rate (u s) := by
      intro s hs
      have hst : s ∈ Icc (0 : ℝ) T := ⟨hr.trans hs.1, hs.2.trans ht⟩
      have hs' := (abs_le.mp (hfg s hst)).1
      have hd := hdiff s hst
      have hg := hge s hs
      apply hRate
      linarith
    have hI := intervalIntegral.integral_mono_on hrt (hvI r t) (huI r t) hmono
    have hV := intervalIntegral.integral_interval_sub_left (hvI 0 t) (hvI 0 r)
    have hU := intervalIntegral.integral_interval_sub_left (huI 0 t) (huI 0 r)
    have hstep := mul_le_mul_of_nonneg_left hI hδ
    rw [← hV, ← hU] at hstep
    dsimp [c]
    linarith
  intro t ht
  have hct := barrierUpper c hc hc0 T ε hT hε hdec t ht
  rw [hdiff t ht]
  linarith [(abs_le.mp (hfg t ht)).2]

private theorem monotoneIntegralFeedbackStability
    (f g u v rate : ℝ → ℝ) (hRate : Monotone rate)
    (δ T ε : ℝ) (hδ : 0 ≤ δ) (hT : 0 ≤ T) (hε : 0 ≤ ε)
    (huI : ∀ a b, IntervalIntegrable (fun s => rate (u s)) volume a b)
    (hvI : ∀ a b, IntervalIntegrable (fun s => rate (v s)) volume a b)
    (hu : ∀ t ∈ Icc (0 : ℝ) T, u t = f t - δ * ∫ s in (0 : ℝ)..t, rate (u s))
    (hv : ∀ t ∈ Icc (0 : ℝ) T, v t = g t - δ * ∫ s in (0 : ℝ)..t, rate (v s))
    (hfg : ∀ t ∈ Icc (0 : ℝ) T, |f t - g t| ≤ ε) :
    ∀ t ∈ Icc (0 : ℝ) T, |u t - v t| ≤ 2 * ε := by
  intro t ht
  have h₁ := upperBound f g u v rate hRate δ T ε hδ hT hε huI hvI hu hv hfg t ht
  have h₂ := upperBound g f v u rate hRate δ T ε hδ hT hε hvI huI hv hu
    (fun s hs => by rw [abs_sub_comm]; exact hfg s hs) t ht
  exact abs_le.mpr ⟨by linarith, h₁⟩
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal

private theorem integrableRate {Ω : Type*} [MeasurableSpace Ω]
    (U : ℝ≥0 → Ω → ℝ) (hU : Regular U) (b : ℝ) (ω : Ω) (a z : ℝ) :
    IntervalIntegrable (fun s : ℝ => if b < U s.toNNReal ω then (1 : ℝ) else 0)
      volume a z := by
  have hm : Measurable (fun s : ℝ => U s.toNNReal ω) :=
    hU.1.comp (measurable_real_toNNReal.prodMk measurable_const)
  have hi : Measurable (fun s : ℝ => if b < U s.toNNReal ω then (1 : ℝ) else 0) :=
    measurable_const.ite (measurableSet_lt measurable_const hm) measurable_const
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
    hi.aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
  by_cases h : b < U s.toNNReal ω <;> simp [h]

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (δ : ℝ) (hδ : 0 ≤ δ) (b x : ℝ)
    (U V : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (hV : IsSolution X δ b x V) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, U t ω = V t ω := by
  filter_upwards [hU.2.2, hV.2.2] with ω hu hv
  intro t
  let rate : ℝ → ℝ := fun y => if b < y then 1 else 0
  have hm : Monotone rate := by
    intro y z hyz
    by_cases hy : b < y
    · simp [rate, hy, hy.trans_le hyz]
    · by_cases hz : b < z <;> simp [rate, hy, hz]
  let F : ℝ → ℝ := fun s => x + X.X s.toNNReal ω
  let u : ℝ → ℝ := fun s => U s.toNNReal ω
  let v : ℝ → ℝ := fun s => V s.toNNReal ω
  have huI : ∀ a z, IntervalIntegrable (fun s => rate (u s)) volume a z :=
    fun a z => integrableRate U hU.2.1 b ω a z
  have hvI : ∀ a z, IntervalIntegrable (fun s => rate (v s)) volume a z :=
    fun a z => integrableRate V hV.2.1 b ω a z
  have hu' : ∀ s ∈ Icc (0 : ℝ) (t : ℝ),
      u s = F s - δ * ∫ r in (0 : ℝ)..s, rate (u r) := by
    intro s hs
    simpa only [u, F, rate, Real.coe_toNNReal _ hs.1] using hu s.toNNReal
  have hv' : ∀ s ∈ Icc (0 : ℝ) (t : ℝ),
      v s = F s - δ * ∫ r in (0 : ℝ)..s, rate (v r) := by
    intro s hs
    simpa only [v, F, rate, Real.coe_toNNReal _ hs.1] using hv s.toNNReal
  have h := monotoneIntegralFeedbackStability F F u v rate hm δ t 0 hδ t.coe_nonneg
    le_rfl huI hvI hu' hv' (by intro s hs; simp) (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩
  have hh : |U t ω - V t ω| ≤ 0 := by simpa [u, v] using h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))
