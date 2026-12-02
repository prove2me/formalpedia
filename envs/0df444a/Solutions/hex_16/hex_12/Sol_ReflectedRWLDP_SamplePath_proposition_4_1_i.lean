-- Prove2me | solution 1 for ReflectedRWLDP.SamplePath.proposition_4_1_i
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:51:06.325365+00:00
-- url     : https://prove2.me/submissions/fe89296b-189b-4227-b477-9ed59105783a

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

section Sec_Infra41

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

/-! ### Variation -/

lemma eVariationOn_add_le (f g : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun x => f x + g x) s ≤ eVariationOn f s + eVariationOn g s := by
  refine iSup_le fun ⟨n, u, hu, us⟩ => ?_
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1)) + g (u (i + 1))) (f (u i) + g (u i))
      ≤ ∑ i ∈ Finset.range n, (edist (f (u (i + 1))) (f (u i)) + edist (g (u (i + 1))) (g (u i))) :=
        Finset.sum_le_sum fun i _ => edist_add_add_le _ _ _ _
    _ = ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) +
          ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) := Finset.sum_add_distrib
    _ ≤ eVariationOn f s + eVariationOn g s :=
        add_le_add (le_iSup_of_le ⟨n, u, hu, us⟩ le_rfl) (le_iSup_of_le ⟨n, u, hu, us⟩ le_rfl)

lemma boundedVariationOn_of_lipschitz {f : ℝ → ℝ} {C : NNReal} (hf : LipschitzWith C f) (a b : ℝ)
    (hab : a ≤ b) : BoundedVariationOn f (Icc a b) := by
  have := hf.locallyBoundedVariationOn (Icc a b) a b ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  rwa [inter_self] at this

/-! ### The reflection map -/

/-- A path of bounded variation on `[0,t]` is bounded below there. -/
lemma bdd_min_of_BV {ξ : ℝ → ℝ} {t : ℝ} (hξ : BoundedVariationOn ξ (Icc 0 t)) (ht : 0 ≤ t) :
    BddBelow (range fun s : Icc (0 : ℝ) t => min (ξ s) 0) := by
  refine ⟨min (ξ 0 - (eVariationOn ξ (Icc 0 t)).toReal) 0, ?_⟩
  rintro _ ⟨s, rfl⟩
  have he := eVariationOn.edist_le ξ s.2 (show (0:ℝ) ∈ Icc 0 t from ⟨le_rfl, ht⟩)
  have hd : |ξ s - ξ 0| ≤ (eVariationOn ξ (Icc 0 t)).toReal := by
    rw [← Real.dist_eq, dist_edist]
    exact ENNReal.toReal_mono hξ he
  simp only
  apply min_le_min_right
  linarith [(abs_le.mp hd).1]

lemma reflect_nonneg {ξ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hb : BddBelow (range fun s : Icc (0 : ℝ) t => min (ξ s) 0)) : 0 ≤ reflect ξ t := by
  unfold reflect
  have := ciInf_le hb ⟨t, ht, le_rfl⟩
  simp only at this
  linarith [min_le_left (ξ t) 0]

/-- **Lemma 5.1** (constant shift): adding `k ≥ 0` on `[0,t]` does not decrease `Ψ(ξ)(t)`. -/
lemma reflect_le_shift {ξ ζ : ℝ → ℝ} {t k : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ k)
    (hb : BddBelow (range fun s : Icc (0 : ℝ) t => min (ξ s) 0))
    (hζ : ∀ s ∈ Icc 0 t, ζ s = ξ s + k) : reflect ξ t ≤ reflect ζ t := by
  unfold reflect
  haveI : Nonempty (Icc (0 : ℝ) t) := ⟨⟨0, le_rfl, ht⟩⟩
  have hbζ : BddBelow (range fun s : Icc (0 : ℝ) t => min (ζ s) 0) := by
    obtain ⟨m, hm⟩ := hb
    refine ⟨m, ?_⟩
    rintro _ ⟨s, rfl⟩
    have : m ≤ min (ξ s) 0 := hm ⟨s, rfl⟩
    show m ≤ min (ζ s) 0
    rw [hζ s s.2]
    exact le_trans this (min_le_min_right _ (by linarith))
  have key : (⨅ s : Icc (0 : ℝ) t, min (ζ s) 0) - k ≤ ⨅ s : Icc (0 : ℝ) t, min (ξ s) 0 := by
    rw [sub_le_iff_le_add]
    have : (⨅ s : Icc (0 : ℝ) t, min (ζ s) 0) - k ≤ ⨅ s : Icc (0 : ℝ) t, min (ξ s) 0 := by
      apply le_ciInf
      intro s
      have : (⨅ s : Icc (0 : ℝ) t, min (ζ s) 0) ≤ min (ζ s) 0 := ciInf_le hbζ s
      rw [hζ s s.2] at this
      have h2 : min (ξ s + k) 0 ≤ min (ξ s) 0 + k := by
        rcases le_total (ξ s) 0 with h | h
        · rw [min_eq_left h]; exact min_le_left _ _
        · rw [min_eq_right h]; exact le_trans (min_le_right _ _) (by linarith)
      linarith
    linarith
  rw [hζ t ⟨ht, le_rfl⟩]
  linarith

/-! ### Exit times and windows -/

lemma reflect_ne_zero_of_lt_exit {ξ : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hlt : ENNReal.ofReal t < exitTime ξ) : reflect ξ t ≠ 0 := by
  intro h0
  have : exitTime ξ ≤ ENNReal.ofReal t :=
    iInf_le_of_le t (iInf_le_of_le ht (iInf_le_of_le h0 le_rfl))
  exact absurd (lt_of_lt_of_le hlt this) (lt_irrefl _)

lemma ofReal_le_exitTime {ξ : ℝ → ℝ} {T : ℝ} (h : ∀ t, 0 < t → t < T → reflect ξ t ≠ 0) :
    ENNReal.ofReal T ≤ exitTime ξ := by
  unfold exitTime
  refine le_iInf fun t => le_iInf fun htp => le_iInf fun hr => ?_
  by_contra hlt
  push Not at hlt
  have htT : t < T := (ENNReal.ofReal_lt_ofReal_iff'.mp hlt).1
  exact h t htp htT hr

lemma window_ofReal {T : ℝ} : window (ENNReal.ofReal T) = Ioo 0 T := by
  ext s
  simp only [window, mem_setOf_eq, mem_Ioo]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (ENNReal.ofReal_lt_ofReal_iff'.mp h2).1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨h2, lt_trans h1 h2⟩⟩

lemma window_mono {τ τ' : ℝ≥0∞} (h : τ ≤ τ') : window τ ⊆ window τ' :=
  fun _ hs => ⟨hs.1, lt_of_lt_of_le hs.2 h⟩

lemma window_top : window ⊤ = Ioi 0 := by
  ext s; simp [window, ENNReal.ofReal_lt_top]

/-! ### The stopped Stieltjes function -/

/-- `σ(t ∧ T)`. -/
noncomputable def stopSt (σ : StieltjesFunction ℝ) (T : ℝ) : StieltjesFunction ℝ where
  toFun t := σ (min t T)
  mono' a b hab := σ.mono (min_le_min_right T hab)
  right_continuous' t := by
    show ContinuousWithinAt (fun s => σ (min s T)) (Ici t) t
    rcases lt_or_ge t T with h | h
    · have hc : ContinuousWithinAt (fun s => σ s) (Ici t) t := σ.right_continuous t
      apply hc.congr_of_eventuallyEq
      · filter_upwards [inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds h)] with s hs
        rw [min_eq_left hs.2.le]
      · rw [min_eq_left h.le]
    · apply (continuousWithinAt_const (b := σ T)).congr
      · intro s hs
        rw [min_eq_right (le_trans h hs)]
      · rw [min_eq_right h]

/-- `σ(t) − σ(t ∧ T)`. -/
noncomputable def restSt (σ : StieltjesFunction ℝ) (T : ℝ) : StieltjesFunction ℝ where
  toFun t := σ t - σ (min t T)
  mono' a b hab := by
    simp only
    rcases le_total b T with hb | hb
    · rw [min_eq_left hb, min_eq_left (le_trans hab hb)]; simp
    · rw [min_eq_right hb]
      rcases le_total a T with ha | ha
      · rw [min_eq_left ha]; linarith [σ.mono hab, σ.mono ha, σ.mono hb]
      · rw [min_eq_right ha]; linarith [σ.mono hab]
  right_continuous' t := by
    show ContinuousWithinAt (fun s => σ s - σ (min s T)) (Ici t) t
    exact (σ.right_continuous t).sub ((stopSt σ T).right_continuous t)

lemma stopSt_apply (σ : StieltjesFunction ℝ) (T t : ℝ) : stopSt σ T t = σ (min t T) := rfl

lemma stop_add_rest (σ : StieltjesFunction ℝ) (T : ℝ) : stopSt σ T + restSt σ T = σ := by
  ext t
  show σ (min t T) + (σ t - σ (min t T)) = σ t
  ring

lemma stopSt_singular {σ : StieltjesFunction ℝ} (hσ : σ.measure.MutuallySingular volume) (T : ℝ) :
    (stopSt σ T).measure.MutuallySingular volume := by
  have hle : (stopSt σ T).measure ≤ σ.measure := by
    conv_rhs => rw [← stop_add_rest σ T]
    rw [StieltjesFunction.measure_add]
    exact Measure.le_add_right le_rfl
  exact hσ.mono_ac (Measure.absolutelyContinuous_of_le hle) Measure.AbsolutelyContinuous.rfl

/-! ### `Λ*(µ) = 0` -/

variable {Ω : Type*} [MeasurableSpace Ω]

open BellWilliams2001.ThresholdPolicy in
lemma LambdaStar_mean (P : Measure Ω) [IsProbabilityMeasure P] {V : Ω → ℝ} (hV : Integrable V P) :
    LambdaStar P V (∫ ω, V ω ∂P) = 0 := by
  unfold LambdaStar
  apply le_antisymm _ zero_le
  rw [← EReal.toENNReal_coe (x := 0)]
  apply EReal.toENNReal_le_toENNReal
  unfold legendre
  refine iSup_le fun θ => ?_
  rw [EReal.coe_ennreal_zero, EReal.sub_nonpos]
  unfold logMGF
  by_cases hfin : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * V ω)) ∂P = ⊤
  · rw [hfin, ENNReal.log_top]; exact le_top
  have hmeas : AEStronglyMeasurable (fun ω => Real.exp (θ * V ω)) P :=
    (Real.continuous_exp.comp_aestronglyMeasurable (hV.aestronglyMeasurable.const_mul θ))
  have hint : Integrable (fun ω => Real.exp (θ * V ω)) P := by
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => (Real.exp_pos _).le)]
    exact lt_top_iff_ne_top.mpr hfin
  have hJ : Real.exp (∫ ω, θ * V ω ∂P) ≤ ∫ ω, Real.exp (θ * V ω) ∂P :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Eventually.of_forall fun _ => mem_univ _) (hV.const_mul θ) hint
  rw [integral_const_mul] at hJ
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω => (Real.exp_pos _).le),
    ENNReal.log_ofReal_of_pos (lt_of_lt_of_le (Real.exp_pos _) hJ)]
  apply EReal.coe_le_coe_iff.mpr
  have := Real.log_le_log (Real.exp_pos _) hJ
  rwa [Real.log_exp] at this

end ReflectedRWLDP.SamplePath

end Sec_Infra41

section Sec_Anti41

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {Ω : Type*} [MeasurableSpace Ω]

lemma eVariationOn_add_const (f : ℝ → ℝ) (k : ℝ) (s : Set ℝ) :
    eVariationOn (fun x => f x + k) s ≤ eVariationOn f s := by
  refine le_trans (eVariationOn_add_le f (fun _ => k) s) ?_
  have h0 : eVariationOn (fun _ : ℝ => k) s = 0 :=
    eVariationOn.constant_on (Set.subsingleton_singleton.anti (by rintro _ ⟨_, _, rfl⟩; rfl))
  rw [h0, add_zero]

lemma IsBVFrom0.add_const {ξ : ℝ → ℝ} (hξ : IsBVFrom0 ξ) (k : ℝ) : IsBVFrom0 (fun t => ξ t + k) := by
  refine ⟨fun t ht => (hξ.1 t ht).add continuousWithinAt_const, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨l, hl⟩ := hξ.2.1 t ht
    exact ⟨l + k, hl.add_const k⟩
  · exact ne_top_of_le_ne_top (hξ.2.2 t ht) (eVariationOn_add_const ξ k _)

/-- Common final step: a competitor `ζ ∈ 𝔹_y` with a decomposition whose cost is below `c`. -/
lemma Bstar_le_of_competitor (P : Measure Ω) (U : ℕ → Ω → ℝ) (p y : ℝ) {ζ g : ℝ → ℝ}
    {σu σd : StieltjesFunction ℝ} (hζ : ζ ∈ Bset p y) (hrep : IsLebRep (Ici 0) ζ g σu σd)
    {c : ℝ≥0∞} (hc : cost P U (exitTime ζ) g σu σd ≤ c) : Bstar P U p y ≤ c := by
  refine le_trans (iInf₂_le ζ hζ) ?_
  unfold rateI
  rw [if_pos ⟨hζ.2.1, hζ.1⟩]
  exact iInf_le_of_le g (iInf_le_of_le σu (iInf_le_of_le σd (iInf_le_of_le hrep hc)))

/-- **Proposition 4.1 (i)**: `B*_y ≤ B*_x` for `0 ≤ x ≤ y`. -/
theorem Bstar_anti (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ) (h : Standing P U p) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : Bstar P U p y ≤ Bstar P U p x := by
  haveI := h.isProbability
  set mu0 := ∫ ω, U 0 ω ∂P
  have hΛmu0 : LambdaStar P (U 0) mu0 = 0 := LambdaStar_mean P h.integrable
  set k := y - x
  have hk : 0 ≤ k := by simp only [k]; linarith
  conv_rhs => unfold Bstar
  refine le_iInf₂ fun ξ hξ => ?_
  obtain ⟨hBV, hξ0, harea⟩ := hξ
  unfold rateI
  rw [if_pos ⟨hξ0, hBV⟩]
  refine le_iInf fun g => le_iInf fun σu => le_iInf fun σd => le_iInf fun hrep => ?_
  have hbdd : ∀ t, 0 ≤ t → BddBelow (range fun s : Icc (0 : ℝ) t => min (ξ s) 0) :=
    fun t ht => bdd_min_of_BV (hBV.2.2 t ht) ht
  have hpos_of : ∀ t, 0 < t → ENNReal.ofReal t < exitTime ξ → 0 < reflect ξ t := fun t ht hlt =>
    lt_of_le_of_ne (reflect_nonneg ht.le (hbdd t ht.le))
      (Ne.symm (reflect_ne_zero_of_lt_exit ht hlt))
  by_cases hτ : exitTime ξ = ⊤
  · -- the path never exits: shift it up by `k`
    set ζ : ℝ → ℝ := fun t => ξ t + k
    have hζBV : IsBVFrom0 ζ := hBV.add_const k
    have hζ0 : ζ 0 = y := by simp only [ζ, k, hξ0]; ring
    have hrefl : ∀ t, 0 < t → reflect ξ t ≤ reflect ζ t := fun t ht =>
      reflect_le_shift ht.le hk (hbdd t ht.le) (fun s _ => rfl)
    have hexit : exitTime ζ = ⊤ := by
      apply ENNReal.eq_top_of_forall_nnreal_le
      intro r
      rw [← ENNReal.ofReal_coe_nnreal]
      apply ofReal_le_exitTime
      intro t ht _
      have := hpos_of t ht (by rw [hτ]; exact ENNReal.ofReal_lt_top)
      exact (lt_of_lt_of_le this (hrefl t ht)).ne'
    have hζB : ζ ∈ Bset p y := by
      refine ⟨hζBV, hζ0, le_trans harea ?_⟩
      unfold areaToExit
      rw [hτ, hexit, window_top]
      apply setLIntegral_mono' measurableSet_Ioi
      intro s hs
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
        (reflect_nonneg (le_of_lt hs) (hbdd s (le_of_lt hs))) (hrefl s hs) h.p_pos.le)
    have hζrep : IsLebRep (Ici 0) ζ g σu σd := by
      refine ⟨hrep.1, hrep.2.1, hrep.2.2.1, hrep.2.2.2.1, hrep.2.2.2.2.1, fun t ht => ?_⟩
      simp only [ζ]
      rw [hrep.2.2.2.2.2 t ht]; ring
    exact Bstar_le_of_competitor P U p y hζB hζrep (by rw [hexit, hτ])
  · -- stop at the exit time `T`, then follow the mean drift `mu0`
    set T := (exitTime ξ).toReal
    have hT0 : 0 ≤ T := ENNReal.toReal_nonneg
    have hτT : exitTime ξ = ENNReal.ofReal T := (ENNReal.ofReal_toReal hτ).symm
    set ζ : ℝ → ℝ := fun t => ξ (min t T) + (k + mu0 * max (t - T) 0)
    set g' : ℝ → ℝ := fun s => if s ≤ T then g s else mu0
    set σu' := stopSt σu T
    set σd' := stopSt σd T
    have hZ1 : ∀ t, t ≤ T → ζ t = ξ t + k := fun t ht => by
      simp only [ζ, min_eq_left ht, max_eq_right (by linarith : t - T ≤ 0)]; ring
    have hZ2 : ∀ t, T ≤ t → ζ t = ξ T + k + mu0 * (t - T) := fun t ht => by
      simp only [ζ, min_eq_right ht, max_eq_left (by linarith : 0 ≤ t - T)]; ring
    have hζ0 : ζ 0 = y := by rw [hZ1 0 hT0, hξ0]; simp only [k]; ring
    -- bounded variation
    have hlin : LipschitzWith (Real.toNNReal |mu0|) (fun t : ℝ => k + mu0 * max (t - T) 0) := by
      apply LipschitzWith.of_dist_le_mul
      intro a b
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (abs_nonneg _)]
      have e := abs_max_sub_max_le_max (a - T) 0 (b - T) 0
      simp only [sub_self, abs_zero] at e
      rw [show a - T - (b - T) = a - b by ring, max_eq_left (abs_nonneg (a - b))] at e
      calc |k + mu0 * max (a - T) 0 - (k + mu0 * max (b - T) 0)|
          = |mu0| * |max (a - T) 0 - max (b - T) 0| := by rw [← abs_mul]; ring_nf
        _ ≤ |mu0| * |a - b| := by gcongr
    have hlinc : Continuous (fun t : ℝ => k + mu0 * max (t - T) 0) := hlin.continuous
    have hstopc : ∀ t, 0 ≤ t → ContinuousWithinAt (fun s => ξ (min s T)) (Ici t) t := by
      intro t ht
      rcases lt_or_ge t T with h1 | h1
      · apply (hBV.1 t ht).congr_of_eventuallyEq
        · filter_upwards [inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds h1)] with s hs
          rw [min_eq_left hs.2.le]
        · rw [min_eq_left h1.le]
      · apply (continuousWithinAt_const (b := ξ T)).congr
        · intro s hs; rw [min_eq_right (le_trans h1 hs)]
        · rw [min_eq_right h1]
    have hζBV : IsBVFrom0 ζ := by
      refine ⟨fun t ht => (hstopc t ht).add hlinc.continuousWithinAt, fun t ht => ?_,
        fun t ht => ?_⟩
      · rcases le_or_gt t T with h1 | h1
        · obtain ⟨l, hl⟩ := hBV.2.1 t ht
          refine ⟨l + k, (hl.add_const k).congr' ?_⟩
          filter_upwards [self_mem_nhdsWithin] with s hs
          exact (hZ1 s (le_trans (le_of_lt hs) h1)).symm
        · refine ⟨ξ T + k + mu0 * (t - T), ?_⟩
          have hc : Continuous fun s : ℝ => ξ T + k + mu0 * (s - T) := by fun_prop
          refine ((hc.tendsto t).mono_left nhdsWithin_le_nhds).congr' ?_
          filter_upwards [inter_mem_nhdsWithin (Iio t) (Ioi_mem_nhds h1)] with s hs
          exact (hZ2 s hs.2.le).symm
      · refine ne_top_of_le_ne_top ?_ (eVariationOn_add_le _ _ _)
        refine ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top (hBV.2.2 T hT0) ?_,
          boundedVariationOn_of_lipschitz hlin 0 t ht⟩
        exact eVariationOn.comp_le_of_monotoneOn ξ (fun s => min s T)
          (fun a _ b _ hab => min_le_min_right T hab)
          (fun s hs => ⟨le_min hs.1 hT0, min_le_right _ _⟩)
    -- the decomposition
    have hg'int : ∀ t, 0 ≤ t → IntegrableOn g' (Icc 0 t) := by
      intro t ht
      have hsplit : Icc (0:ℝ) t = (Icc 0 t ∩ Iic T) ∪ (Icc 0 t ∩ Ioi T) := by
        rw [← inter_union_distrib_left, Iic_union_Ioi, inter_univ]
      rw [hsplit]
      refine IntegrableOn.union ?_ ?_
      · refine ((hrep.1 t ht).mono_set inter_subset_left).congr_fun (fun s hs => ?_)
          (measurableSet_Icc.inter measurableSet_Iic)
        simp only [g', if_pos (show s ≤ T from hs.2)]
      · refine (integrableOn_const (C := mu0)
          ((measure_mono inter_subset_left).trans_lt measure_Icc_lt_top).ne).congr_fun (fun s hs => ?_)
          (measurableSet_Icc.inter measurableSet_Ioi)
        simp only [g', if_neg (not_le.mpr (show T < s from hs.2))]
    have hζrep : IsLebRep (Ici 0) ζ g' σu' σd' := by
      refine ⟨fun t ht => hg'int t ht, fun t ht => hrep.2.1 _ (le_trans (min_le_left _ _) ht),
        fun t ht => hrep.2.2.1 _ (le_trans (min_le_left _ _) ht),
        stopSt_singular hrep.2.2.2.1 T, stopSt_singular hrep.2.2.2.2.1 T, fun t ht => ?_⟩
      have ht' : (0:ℝ) ≤ t := ht
      have hEq : ∀ b, 0 ≤ b → b ≤ T → ∫ s in (0:ℝ)..b, g' s = ∫ s in (0:ℝ)..b, g s := by
        intro b hb hbT
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le hb] at hs
        simp only [g', if_pos (le_trans hs.2 hbT)]
      rw [stopSt_apply, stopSt_apply, hζ0]
      rcases le_total t T with h1 | h1
      · rw [hZ1 t h1, hEq t ht' h1, min_eq_left h1, hrep.2.2.2.2.2 t ht', hξ0]
        simp only [k]; ring
      · have hii : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t → IntervalIntegrable g' volume a b := by
          intro a b ha hab hbt
          apply IntegrableOn.intervalIntegrable
          rw [uIcc_of_le hab]
          exact (hg'int t ht').mono_set (Icc_subset_Icc ha hbt)
        rw [hZ2 t h1, ← intervalIntegral.integral_add_adjacent_intervals (hii 0 T le_rfl hT0 h1)
            (hii T t hT0 h1 le_rfl), hEq T hT0 le_rfl,
          intervalIntegral_eq_const h1 (k := mu0) fun s hs => by
            simp only [g', if_neg (not_le.mpr hs.1)],
          min_eq_right h1, hrep.2.2.2.2.2 T hT0, hξ0]
        simp only [k]; ring
    -- exit time and area
    have hrefl : ∀ t, 0 < t → t < T → reflect ξ t ≤ reflect ζ t := fun t ht htT =>
      reflect_le_shift ht.le hk (hbdd t ht.le) (fun s hs => hZ1 s (le_trans hs.2 htT.le))
    have hexit : ENNReal.ofReal T ≤ exitTime ζ := by
      apply ofReal_le_exitTime
      intro t ht htT
      have := hpos_of t ht (by rw [hτT]; exact (ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨htT, by linarith⟩))
      exact (lt_of_lt_of_le this (hrefl t ht htT)).ne'
    have hζB : ζ ∈ Bset p y := by
      refine ⟨hζBV, hζ0, le_trans harea ?_⟩
      unfold areaToExit
      refine le_trans ?_ (lintegral_mono_set (window_mono hexit))
      rw [hτT, window_ofReal]
      apply setLIntegral_mono' measurableSet_Ioo
      intro s hs
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
        (reflect_nonneg hs.1.le (hbdd s hs.1.le)) (hrefl s hs.1 hs.2) h.p_pos.le)
    -- the cost
    refine Bstar_le_of_competitor P U p y hζB hζrep ?_
    unfold cost
    have hup : ∀ σ : StieltjesFunction ℝ, ∀ τ' : ℝ≥0∞,
        upTo (stopSt σ T) τ' ≤ upTo σ (exitTime ξ) := by
      intro σ τ'
      unfold upTo
      refine iSup_le fun t => iSup_le fun ht => iSup_le fun _ => ?_
      rw [stopSt_apply]
      refine le_iSup_of_le (min t T) (le_iSup_of_le (le_min ht hT0) (le_iSup_of_le ?_ le_rfl))
      rw [hτT]; exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
    have hA : ∫⁻ s in window (exitTime ζ), LambdaStar P (U 0) (g' s) ≤
        ∫⁻ s in window (exitTime ξ), LambdaStar P (U 0) (g s) := by
      have hsub : window (exitTime ζ) ⊆ Ioi 0 := fun s hs => hs.1
      calc ∫⁻ s in window (exitTime ζ), LambdaStar P (U 0) (g' s)
          ≤ ∫⁻ s in Ioi 0, LambdaStar P (U 0) (g' s) := lintegral_mono_set hsub
        _ = (∫⁻ s in Ioc 0 T, LambdaStar P (U 0) (g' s)) +
              ∫⁻ s in Ioi T, LambdaStar P (U 0) (g' s) := by
            have hsplit := lintegral_union (μ := volume)
              (f := fun s => LambdaStar P (U 0) (g' s)) measurableSet_Ioi
              (Ioc_disjoint_Ioi_same (a := (0:ℝ)) (b := T))
            rw [Ioc_union_Ioi_eq_Ioi hT0] at hsplit
            exact hsplit
        _ = ∫⁻ s in Ioc 0 T, LambdaStar P (U 0) (g s) := by
            rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ≥0∞))
              (fun s hs => by simp only [g', if_neg (not_le.mpr (show T < s from hs)), hΛmu0]),
              lintegral_zero]
            simp only [add_zero]
            exact setLIntegral_congr_fun measurableSet_Ioc fun s hs => by
              simp only [g', if_pos hs.2]
        _ = ∫⁻ s in window (exitTime ξ), LambdaStar P (U 0) (g s) := by
            rw [hτT, window_ofReal]
            exact (setLIntegral_congr Ioo_ae_eq_Ioc).symm
    have h1 := hup σu (exitTime ζ)
    have h2 := hup σd (exitTime ζ)
    gcongr

end ReflectedRWLDP.SamplePath

end Sec_Anti41

open ReflectedRWLDP.SamplePath in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ)
    (h : Standing P U p) : AntitoneOn (Bstar P U p) (Icc 0 (ybar P U p)) :=
  fun x hx _ _ hxy => Bstar_anti P U p h hx.1 hxy
