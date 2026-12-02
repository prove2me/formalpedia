-- Prove2me | solution 1 for ReflectedRWLDP.SamplePath.Bstar_finite
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:40:04.016918+00:00
-- url     : https://prove2.me/submissions/e8ba504e-ba50-4725-b99d-e0625df27360

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_8f.hex_cc.Def_MFGLimit_LDP_LDP
import Definitions.hex_21.hex_1a.Def_ReflectedRWLDP_SamplePath_PathSpace
import Definitions.hex_d1.hex_c6.Def_ReflectedRWLDP_SamplePath_LDP
import Definitions.hex_90.hex_0c.Def_ReflectedRWLDP_SamplePath_Model
import Definitions.hex_fd.hex_1c.Def_ReflectedRWLDP_SamplePath_RateFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal


section Sec_Finite41

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {Ω : Type*} [MeasurableSpace Ω]

open BellWilliams2001.ThresholdPolicy in
/-- `Λ*(v)` is finite as soon as both `P(V ≥ v)` and `P(V ≤ v)` are positive. -/
lemma legendre_le_of_two_sided (P : Measure Ω) [IsFiniteMeasure P] (V : Ω → ℝ) (hV : Measurable V)
    (v : ℝ) (h1 : 0 < P {ω | v ≤ V ω}) (h2 : 0 < P {ω | V ω ≤ v}) :
    legendre (logMGF P V) v ≤ ((max (-Real.log (P {ω | v ≤ V ω}).toReal)
      (-Real.log (P {ω | V ω ≤ v}).toReal) : ℝ) : EReal) := by
  unfold legendre
  refine iSup_le fun θ => ?_
  have key : ∀ A : Set Ω, MeasurableSet A → (∀ ω ∈ A, θ * v ≤ θ * V ω) → 0 < P A →
      ((θ * v + Real.log (P A).toReal : ℝ) : EReal) ≤ logMGF P V θ := by
    intro A hA hAv hA0
    have hAt : P A ≠ ⊤ := measure_ne_top P A
    unfold logMGF
    calc ((θ * v + Real.log (P A).toReal : ℝ) : EReal)
        = ENNReal.log (ENNReal.ofReal (Real.exp (θ * v)) * P A) := by
          rw [ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
            ENNReal.log_pos_real hA0.ne' hAt, EReal.coe_add]
      _ ≤ ENNReal.log (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * V ω)) ∂P) := by
          apply ENNReal.log_le_log
          calc ENNReal.ofReal (Real.exp (θ * v)) * P A
              = ∫⁻ _ in A, ENNReal.ofReal (Real.exp (θ * v)) ∂P := (setLIntegral_const A _).symm
            _ ≤ ∫⁻ ω in A, ENNReal.ofReal (Real.exp (θ * V ω)) ∂P :=
                setLIntegral_mono' hA fun ω hω =>
                  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hAv ω hω))
            _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * V ω)) ∂P := setLIntegral_le_lintegral A _
  have fin : ∀ A : Set Ω, ((θ * v : ℝ) : EReal) - ((θ * v + Real.log (P A).toReal : ℝ) : EReal) =
      ((-Real.log (P A).toReal : ℝ) : EReal) := by
    intro A; rw [← EReal.coe_sub]; congr 1; ring
  rcases le_total 0 θ with hθ | hθ
  · have := key {ω | v ≤ V ω} (measurableSet_le measurable_const hV)
      (fun ω hω => mul_le_mul_of_nonneg_left hω hθ) h1
    calc ((θ * v : ℝ) : EReal) - logMGF P V θ
        ≤ ((θ * v : ℝ) : EReal) - ((θ * v + Real.log (P {ω | v ≤ V ω}).toReal : ℝ) : EReal) :=
          EReal.sub_le_sub le_rfl this
      _ = _ := fin _
      _ ≤ _ := EReal.coe_le_coe_iff.mpr (le_max_left _ _)
  · have := key {ω | V ω ≤ v} (measurableSet_le hV measurable_const)
      (fun ω hω => mul_le_mul_of_nonpos_left hω hθ) h2
    calc ((θ * v : ℝ) : EReal) - logMGF P V θ
        ≤ ((θ * v : ℝ) : EReal) - ((θ * v + Real.log (P {ω | V ω ≤ v}).toReal : ℝ) : EReal) :=
          EReal.sub_le_sub le_rfl this
      _ = _ := fin _
      _ ≤ _ := EReal.coe_le_coe_iff.mpr (le_max_right _ _)

/-- A positive-probability event `{V > 0}` contains a positive-probability event `{V ≥ c}`. -/
lemma exists_pos_level (P : Measure Ω) {V : Ω → ℝ} (h : 0 < P {ω | 0 < V ω}) :
    ∃ c > 0, 0 < P {ω | c ≤ V ω} := by
  by_contra hc
  push Not at hc
  have hU : {ω | 0 < V ω} = ⋃ n : ℕ, {ω | 1 / ((n : ℝ) + 1) ≤ V ω} := by
    ext ω
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · intro hω
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hω
      exact ⟨n, hn.le⟩
    · rintro ⟨n, hn⟩
      exact lt_of_lt_of_le (by positivity) hn
  rw [hU, measure_iUnion_null fun n => nonpos_iff_eq_zero.mp (hc _ (by positivity))] at h
  exact lt_irrefl _ h

/-- A real random variable with negative mean is negative with positive probability. -/
lemma prob_neg_pos (P : Measure Ω) [IsProbabilityMeasure P] {V : Ω → ℝ}
    (hmean : ∫ ω, V ω ∂P < 0) : 0 < P {ω | V ω < 0} := by
  by_contra h0
  push Not at h0
  have hae : ∀ᵐ ω ∂P, 0 ≤ V ω := by
    rw [ae_iff]
    simpa [not_le] using nonpos_iff_eq_zero.mp h0
  exact absurd (integral_nonneg_of_ae hae) (not_le.mpr hmean)

lemma intervalIntegral_eq_const {g : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b)
    (hg : ∀ s ∈ Ioc a b, g s = k) : ∫ s in a..b, g s = (b - a) * k := by
  rw [intervalIntegral.integral_of_le hab, setIntegral_congr_fun measurableSet_Ioc hg,
    setIntegral_const]
  simp [Real.volume_Ioc, hab, smul_eq_mul]

lemma reflect_eq_self {ξ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (h : ∀ s ∈ Icc 0 t, 0 ≤ ξ s) :
    reflect ξ t = ξ t := by
  unfold reflect
  have : ∀ s : Icc (0 : ℝ) t, min (ξ s) 0 = 0 := fun s => min_eq_right (h s s.2)
  simp_rw [this]
  haveI : Nonempty (Icc (0 : ℝ) t) := ⟨⟨0, le_rfl, ht⟩⟩
  rw [ciInf_const, sub_zero]

/-- **`B*_y < ∞`**: the tent path from `y` (slope `c` up to `t₁`, then slope `−d` back to `0`) lies
in `𝔹_y` and has finite cost. -/
theorem Bstar_finite_proof (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ) (h : Standing P U p) (y : ℝ)
    (hy : 0 ≤ y) : Bstar P U p y < ⊤ := by
  haveI := h.isProbability
  have hpp := h.p_pos
  set V := U 0
  have hVm : Measurable V := h.measurable 0
  obtain ⟨c, hc, hPc⟩ := exists_pos_level P h.assumption_2_3
  obtain ⟨d, hd, hPd'⟩ := exists_pos_level P (V := fun ω => -V ω)
    (by simpa using prob_neg_pos P h.mean_neg)
  have hPd : 0 < P {ω | V ω ≤ -d} := by
    have : {ω | V ω ≤ -d} = {ω | d ≤ -V ω} := by ext ω; simp only [mem_setOf_eq]; constructor <;> intro <;> linarith
    rw [this]; exact hPd'
  -- two-sided positivity at `c` and at `-d`
  have hc2 : 0 < P {ω | V ω ≤ c} :=
    lt_of_lt_of_le hPd (measure_mono fun ω (hω : V ω ≤ -d) => (by show V ω ≤ c; linarith))
  have hd2 : 0 < P {ω | -d ≤ V ω} :=
    lt_of_lt_of_le hPc (measure_mono fun ω (hω : c ≤ V ω) => (by show -d ≤ V ω; linarith))
  have hLc := legendre_le_of_two_sided P V hVm c hPc hc2
  have hLd := legendre_le_of_two_sided P V hVm (-d) hd2 hPd
  set Kc := max (-Real.log (P {ω | c ≤ V ω}).toReal) (-Real.log (P {ω | V ω ≤ c}).toReal)
  set Kd := max (-Real.log (P {ω | -d ≤ V ω}).toReal) (-Real.log (P {ω | V ω ≤ -d}).toReal)
  -- the tent path
  set t1 : ℝ := 2 * (1 + 1 / c)
  have ht1 : 0 < t1 := by positivity
  set T : ℝ := y + c * t1
  have hT : 0 < T := by positivity
  set t2 : ℝ := t1 + T / d
  have ht12 : t1 < t2 := by simp only [t2]; have : 0 < T / d := by positivity
                            linarith
  set ξ : ℝ → ℝ := fun t => y + c * min t t1 - d * max (t - t1) 0
  set g : ℝ → ℝ := fun s => if s ≤ t1 then c else -d
  have hξ1 : ∀ t, t ≤ t1 → ξ t = y + c * t := fun t ht => by
    simp only [ξ, min_eq_left ht, max_eq_right (by linarith : t - t1 ≤ 0)]; ring
  have hξ2 : ∀ t, t1 ≤ t → ξ t = T - d * (t - t1) := fun t ht => by
    simp only [ξ, T, min_eq_right ht, max_eq_left (by linarith : 0 ≤ t - t1)]
  have hξ0 : ξ 0 = y := by rw [hξ1 0 ht1.le]; ring
  have hξnn : ∀ s ∈ Icc 0 t2, 0 ≤ ξ s := by
    intro s hs
    rcases le_total s t1 with h1 | h1
    · rw [hξ1 s h1]; nlinarith [hs.1]
    · rw [hξ2 s h1]
      have : d * (s - t1) ≤ T := by
        have := hs.2; simp only [t2] at this
        have h' : s - t1 ≤ T / d := by linarith
        calc d * (s - t1) ≤ d * (T / d) := mul_le_mul_of_nonneg_left h' hd.le
          _ = T := by field_simp
      linarith
  have hξt2 : ξ t2 = 0 := by
    rw [hξ2 t2 ht12.le]; simp only [t2]; field_simp; ring
  -- exit time
  have hexit_le : exitTime ξ ≤ ENNReal.ofReal t2 := by
    unfold exitTime
    refine iInf_le_of_le t2 (iInf_le_of_le (by linarith) (iInf_le_of_le ?_ le_rfl))
    rw [reflect_eq_self (by linarith) fun s hs => hξnn s ⟨hs.1, hs.2⟩, hξt2]
  have hexit_ge : ENNReal.ofReal t1 ≤ exitTime ξ := by
    unfold exitTime
    refine le_iInf fun t => le_iInf fun htp => le_iInf fun hr => ?_
    by_contra hlt
    push Not at hlt
    have htt : t < t1 := (ENNReal.ofReal_lt_ofReal_iff ht1).mp hlt
    rw [reflect_eq_self htp.le fun s hs => hξnn s ⟨hs.1, by linarith [hs.2]⟩,
      hξ1 t htt.le] at hr
    nlinarith
  -- continuity and bounded variation
  have hξc : Continuous ξ := by
    simp only [ξ]; fun_prop
  have hξL : LipschitzWith (Real.toNNReal (c + d)) ξ := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by linarith)]
    have e1 := abs_min_sub_min_le_max a t1 b t1
    have e2 := abs_max_sub_max_le_max (a - t1) 0 (b - t1) 0
    simp only [sub_self, abs_zero] at e1 e2
    rw [show a - t1 - (b - t1) = a - b by ring] at e2
    rw [max_eq_left (abs_nonneg (a - b))] at e1 e2
    calc |ξ a - ξ b| = |c * (min a t1 - min b t1) - d * (max (a - t1) 0 - max (b - t1) 0)| := by
          simp only [ξ]; ring_nf
      _ ≤ |c * (min a t1 - min b t1)| + |d * (max (a - t1) 0 - max (b - t1) 0)| := abs_sub _ _
      _ = c * |min a t1 - min b t1| + d * |max (a - t1) 0 - max (b - t1) 0| := by
          rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_pos hd]
      _ ≤ c * |a - b| + d * |a - b| := by gcongr
      _ = (c + d) * |a - b| := by ring
  have hBV : IsBVFrom0 ξ := by
    refine ⟨fun t _ => hξc.continuousWithinAt, fun t _ => ⟨ξ t,
      (hξc.tendsto t).mono_left nhdsWithin_le_nhds⟩, fun t ht => ?_⟩
    have := hξL.locallyBoundedVariationOn (Icc 0 t) 0 t ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
    rwa [inter_self] at this
  -- area
  have harea : 1 ≤ areaToExit p ξ := by
    unfold areaToExit
    have hsub : Ioo (t1 / 2) t1 ⊆ window (exitTime ξ) := by
      intro s hs
      refine ⟨by linarith [hs.1], lt_of_lt_of_le ?_ hexit_ge⟩
      exact (ENNReal.ofReal_lt_ofReal_iff ht1).mpr hs.2
    calc (1 : ℝ≥0∞) ≤ volume (Ioo (t1 / 2) t1) := by
          rw [Real.volume_Ioo]
          apply ENNReal.one_le_ofReal.mpr
          simp only [t1]
          have : 0 ≤ 1 / c := by positivity
          linarith
      _ = ∫⁻ _ in Ioo (t1 / 2) t1, 1 := (setLIntegral_one _).symm
      _ ≤ ∫⁻ s in Ioo (t1 / 2) t1, ENNReal.ofReal (reflect ξ s ^ p) := by
          apply setLIntegral_mono' measurableSet_Ioo
          intro s hs
          rw [reflect_eq_self (by linarith [hs.1]) fun u hu => hξnn u ⟨hu.1, by linarith [hu.2,
            hs.2]⟩, hξ1 s hs.2.le]
          apply ENNReal.one_le_ofReal.mpr
          apply Real.one_le_rpow _ hpp.le
          have h1 : c * (t1 / 2) = c + 1 := by simp only [t1]; field_simp
          nlinarith [hs.1]
      _ ≤ ∫⁻ s in window (exitTime ξ), ENNReal.ofReal (reflect ξ s ^ p) :=
          lintegral_mono_set hsub
  have hBset : ξ ∈ Bset p y := ⟨hBV, hξ0, harea⟩
  -- the Lebesgue decomposition
  set σ0 : StieltjesFunction ℝ := StieltjesFunction.const ℝ 0
  have hgm : Measurable g := Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hgb : ∀ s, ‖g s‖ ≤ max c d := fun s => by
    simp only [g, Real.norm_eq_abs]
    split_ifs
    · rw [abs_of_pos hc]; exact le_max_left _ _
    · rw [abs_neg, abs_of_pos hd]; exact le_max_right _ _
  have hgi : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b =>
    intervalIntegrable_iff.mpr (Measure.integrableOn_of_bounded (M := max c d)
      (show volume (Ioc (min a b) (max a b)) ≠ ⊤ from measure_Ioc_lt_top.ne)
      hgm.aestronglyMeasurable (Eventually.of_forall hgb))
  have hint : ∀ t, 0 ≤ t → ξ t = ξ 0 + ∫ s in (0:ℝ)..t, g s := by
    intro t ht
    rcases le_total t t1 with h1 | h1
    · rw [intervalIntegral_eq_const ht (k := c) fun s hs => by
        simp only [g]; rw [if_pos (le_trans hs.2 h1)], hξ1 t h1, hξ0]; ring
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hgi 0 t1) (hgi t1 t),
        intervalIntegral_eq_const ht1.le (k := c) fun s hs => by simp only [g]; rw [if_pos hs.2],
        intervalIntegral_eq_const h1 (k := -d) fun s hs => by
          simp only [g]; rw [if_neg (not_le.mpr hs.1)],
        hξ2 t h1, hξ0]
      simp only [T]; ring
  have hrep : IsLebRep (Ici 0) ξ g σ0 σ0 := by
    refine ⟨fun t _ => Measure.integrableOn_of_bounded (M := max c d) measure_Icc_lt_top.ne
      hgm.aestronglyMeasurable (Eventually.of_forall hgb), fun t _ => rfl, fun t _ => rfl, ?_, ?_,
      fun t ht => ?_⟩
    · rw [StieltjesFunction.measure_const]; exact Measure.MutuallySingular.zero_left
    · rw [StieltjesFunction.measure_const]; exact Measure.MutuallySingular.zero_left
    · rw [hint t ht]; simp [σ0]
  -- the cost
  have hupTo : ∀ τ, upTo σ0 τ = 0 := fun τ => by
    unfold upTo; simp [σ0]
  have hΛ : ∀ s, LambdaStar P V (g s) ≤ ENNReal.ofReal (max Kc Kd) := by
    intro s
    unfold LambdaStar
    rw [← EReal.real_coe_toENNReal]
    apply EReal.toENNReal_le_toENNReal
    simp only [g]
    split_ifs
    · exact le_trans hLc (EReal.coe_le_coe_iff.mpr (le_max_left _ _))
    · exact le_trans hLd (EReal.coe_le_coe_iff.mpr (le_max_right _ _))
  have hcost : cost P U (exitTime ξ) g σ0 σ0 < ⊤ := by
    unfold cost
    rw [hupTo, mul_zero, mul_zero, add_zero, add_zero]
    have hw : window (exitTime ξ) ⊆ Ioo 0 t2 := by
      intro s hs
      refine ⟨hs.1, ?_⟩
      have := lt_of_lt_of_le hs.2 hexit_le
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp this
    calc ∫⁻ s in window (exitTime ξ), LambdaStar P (U 0) (g s)
        ≤ ∫⁻ _ in Ioo 0 t2, ENNReal.ofReal (max Kc Kd) :=
          le_trans (lintegral_mono_set hw) (lintegral_mono fun s => hΛ s)
      _ = ENNReal.ofReal (max Kc Kd) * volume (Ioo 0 t2) := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  have hrate : rateI P U y ξ ≤ cost P U (exitTime ξ) g σ0 σ0 := by
    unfold rateI
    rw [if_pos ⟨hξ0, hBV⟩]
    exact iInf_le_of_le g (iInf_le_of_le σ0 (iInf_le_of_le σ0 (iInf_le_of_le hrep le_rfl)))
  calc Bstar P U p y ≤ rateI P U y ξ := iInf₂_le ξ hBset
    _ ≤ _ := hrate
    _ < ⊤ := hcost

end ReflectedRWLDP.SamplePath

end Sec_Finite41

open MeasureTheory ReflectedRWLDP.SamplePath in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ)
    (h : Standing P U p) (y : ℝ) (hy : 0 ≤ y) : Bstar P U p y < ⊤ :=
  Bstar_finite_proof P U p h y hy
