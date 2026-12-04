-- Prove2me | solution 1 for tiltedResolventLaplaceRightSlopeEqualsExtendedMeanV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:53:54.330247+00:00
-- url     : https://prove2.me/submissions/f6567a5b-0f0e-4ad8-b5be-86c0d0342231

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.ENNReal.Lemmas
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution
    (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hSupport : Q (Iio 0) = 0) (k : ℝ → ℝ) (a : ℝ)
    (hLaplace : ∀ h : ℝ, 0 < h →
      (∫ x, Real.exp (-h*x) ∂Q) = (1 + (k (a+h)-k a))⁻¹) :
    Tendsto (fun h : ℝ => ENNReal.ofReal ((k (a+h)-k a)/h))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫⁻ x, ENNReal.ofReal x ∂Q)) := by
  let u := 𝓝[>] (0 : ℝ)
  let D (h x : ℝ) := (1-Real.exp (-h*x))/h
  let E (h x : ℝ) := Real.exp (-h*x)
  let B (h : ℝ) := ∫ x, E h x ∂Q
  let m := ∫⁻ x, ENNReal.ofReal x ∂Q
  have hp : ∀ᶠ h in u, 0 < h := eventually_mem_nhdsWithin
  have hs : ∀ᵐ x ∂Q, 0 ≤ x := by
    apply ae_iff.mpr
    rw [show {x : ℝ | ¬0 ≤ x} = Iio 0 by ext x; simp]
    exact hSupport
  have hE (h : ℝ) : Measurable (E h) :=
    (measurable_const.mul measurable_id).exp
  have hDw (h : ℝ) : Measurable (fun x => ENNReal.ofReal (D h x)) :=
    ENNReal.continuous_ofReal.measurable.comp ((measurable_const.sub (hE h)).div_const h)
  have hDlim (x : ℝ) : Tendsto (fun h => ENNReal.ofReal (D h x)) u (𝓝 (ENNReal.ofReal x)) := by
    have hU : HasDerivAt (fun h : ℝ => -h*x) (-x) 0 := by
      simpa [id] using ((hasDerivAt_id (0 : ℝ)).neg.mul_const x)
    have hV := (Real.hasDerivAt_exp ((-(0:ℝ))*x)).comp (0:ℝ) hU
    have hW := hV.const_sub (1:ℝ)
    have hT := hW.tendsto_slope_zero_right
    apply ENNReal.tendsto_ofReal
    simpa [D,u,div_eq_inv_mul,smul_eq_mul,Function.comp_def] using hT
  have hDom (h x : ℝ) (hh : 0 < h) : D h x ≤ x := by
    apply (div_le_iff₀ hh).2
    have he := Real.add_one_le_exp (-h*x)
    linarith
  have hI : Tendsto (fun h => ∫⁻ x, ENNReal.ofReal (D h x) ∂Q) u (𝓝 m) := by
    refine tendsto_of_le_liminf_of_limsup_le ?_ ?_ (by isBoundedDefault) (by isBoundedDefault)
    · rw [show m = ∫⁻ x, liminf (fun h => ENNReal.ofReal (D h x)) u ∂Q from
        lintegral_congr fun x => (hDlim x).liminf_eq.symm]
      exact lintegral_liminf_le hDw
    · refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [hp] with h hh
      exact lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hDom h x hh))
  have hBlim : Tendsto B u (𝓝 1) := by
    have hT (x : ℝ) : Tendsto (fun h => E h x) u (𝓝 1) := by
      have hc : Continuous (fun h : ℝ => E h x) := by unfold E; fun_prop
      have ht : Tendsto (fun h : ℝ => E h x) u (𝓝 (E 0 x)) :=
        (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      simpa [E] using ht
    have h := tendsto_integral_filter_of_dominated_convergence (μ := Q) (F := E)
      (l := u) (f := fun _ => (1:ℝ)) (fun _ => 1)
      (Eventually.of_forall (fun h => (hE h).aestronglyMeasurable)) ?_ (integrable_const _)
      (Eventually.of_forall hT)
    · simpa only [B,integral_const,probReal_univ,one_smul] using h
    · filter_upwards [hp] with h hh
      filter_upwards [hs] with x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh.le) hx)
  have hExpInt (h : ℝ) (hp : 0 < h) : Integrable (E h) Q := by
    apply (integrable_const (1:ℝ)).mono' (hE h).aestronglyMeasurable
    filter_upwards [hs] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) hx)
  have hCalc (h : ℝ) (hh : 0 < h) :
      (∫⁻ x, ENNReal.ofReal (D h x) ∂Q) = ENNReal.ofReal ((1-B h)/h) := by
    have hL : Integrable (D h) Q := ((integrable_const (1:ℝ)).sub (hExpInt h hh)).div_const h
    have hN : 0 ≤ᵐ[Q] D h := by
      filter_upwards [hs] with x hx
      exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh.le) hx))) hh.le
    rw [← ofReal_integral_eq_lintegral_ofReal hL hN]
    change ENNReal.ofReal (∫ x, (1-E h x)/h ∂Q) = ENNReal.ofReal ((1-B h)/h)
    rw [integral_div,integral_sub (integrable_const _) (hExpInt h hh), integral_const]
    simp only [probReal_univ,one_smul,B]
  have hBE : Tendsto (fun h => ENNReal.ofReal (B h)) u (𝓝 (1 : ENNReal)) := by
    simpa only [ENNReal.ofReal_one] using ENNReal.tendsto_ofReal hBlim
  have hRat := ENNReal.Tendsto.div hI (Or.inr one_ne_zero) hBE (Or.inl ENNReal.one_ne_top)
  rw [div_one] at hRat
  refine hRat.congr' ?_
  filter_upwards [hp,hBlim.eventually (Ioi_mem_nhds (show (0:ℝ)<1 from zero_lt_one))] with h hh hb
  have hb' : B h ≠ 0 := hb.ne'
  have hh' := hLaplace h hh
  change B h = _ at hh'
  have hc : 1 + (k (a+h)-k a) ≠ 0 := by
    intro hz
    exact hb' (by simp [hh',hz])
  rw [hCalc h hh,← ENNReal.ofReal_div_of_pos hb]
  congr 1
  rw [hh']
  field_simp <;> ring
