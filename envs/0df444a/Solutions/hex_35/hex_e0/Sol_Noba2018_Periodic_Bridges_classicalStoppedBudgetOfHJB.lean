-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.classicalStoppedBudgetOfHJB
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T21:14:24.498651+00:00
-- url     : https://prove2.me/submissions/6db2a801-5b53-4248-8a81-3f8ba9efbd26

import Theorems.hex_3b.hex_52.Thm_LoeffenRenaud2010_Bridges_real_dominated_path_budget_limits
import Theorems.hex_cc.hex_48.Thm_Noba2018_Periodic_Bridges_classicalSmoothRightAverage
import Theorems.hex_7a.hex_d8.Thm_Noba2018_Periodic_Bridges_classicalCappedSmoothGeneratorTest
import Theorems.hex_cf.hex_99.Thm_Noba2018_Periodic_Bridges_classicalShiftAverageLimit
import Theorems.hex_11.hex_df.Thm_Noba2018_Periodic_Bridges_classicalStoppedSmoothBudgetOfGenerator
import Theorems.hex_47.hex_1b.Thm_Noba2018_Periodic_Bridges_classicalFrozenPaidMonoCapV2
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Metric AvramDividend.Classical Noba2018.Periodic Noba2018.Periodic.Bridges
open scoped NNReal ENNReal Convolution Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

private theorem truncatedContinuousHalfline (f : ℝ → ℝ)
    (hf : ContinuousOn f (Ici 0)) (hz : ∀ t < 0, f t = 0) :
    Measurable f ∧ LocallyIntegrable f volume := by
  let G := fun x => f (max 0 x)
  have hG : Continuous G := by
    rw [← continuousOn_univ]
    exact hf.comp (continuous_const.max continuous_id).continuousOn
      (fun x _ => mem_Ici.2 (le_max_left _ _))
  have he : (Ici 0).indicator G = f := by
    funext x
    by_cases h : 0 ≤ x
    · simp [G,h]
    · simp [h,hz x (lt_of_not_ge h)]
  rw [← he]
  exact ⟨hG.measurable.indicator measurableSet_Ici,
    hG.locallyIntegrable.indicator measurableSet_Ici⟩

private theorem integrableShiftOnCompact
    (μ : Measure ℝ) [IsFiniteMeasure μ] (a b x : ℝ) (hμ : ∀ᵐ s ∂μ, s ∈ Icc a b)
    (f : ℝ → ℝ) (hfm : Measurable f) (hCont : ContinuousOn f (Ici 0))
    (hzero : ∀ y < 0, f y = 0) : Integrable (fun s => f (x+s)) μ := by
  let B := max 0 (x+b)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := B)).exists_bound_of_continuousOn
    (hCont.mono fun y hy => hy.1)
  have hC0 := (norm_nonneg _).trans (hC 0 ⟨le_rfl,le_max_left _ _⟩)
  apply Integrable.of_bound ((hfm.comp (measurable_const.add measurable_id)).aestronglyMeasurable) C
  filter_upwards [hμ] with s hs
  by_cases h : 0 ≤ x+s
  · exact hC _ ⟨h,(add_le_add_right hs.2 x).trans (le_max_right _ _)⟩
  · simp [hzero _ (lt_of_not_ge h),hC0]


/-- Remove the smooth approximation and the strictly positive state shift
in a bounded stopped classical budget. The exact original cash stays fixed;
the terminal converges to the right-continuous candidate even at zero. -/
theorem solution
    (X : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ)
    (x R q : ℝ) (hq : 0 ≤ q) (hD : IsAdmissible X x D) [𝓕.IsRightContinuous]
    (H : ℝ≥0) (hH : 0 < H) (θ : Ω → ℝ≥0)
    (hStop : IsStoppingTime 𝓕 (fun ω => (θ ω : ℝ≥0∞)))
    (hHθ : ∀ ω, θ ω ≤ H)
    (hθ : ∀ ω, (θ ω : ℝ≥0∞) ≤ ruinTime X x D ω)
    (hR : ∀ ω t, t ≤ θ ω → x + X.X t ω ≤ R) (hR0 : 0 ≤ R)
    (f : ℝ → ℝ) (hf0 : ∀ t, 0 ≤ f t) (hfM : Monotone f) (hfz : ∀ t < 0, f t = 0)
    (hfC : ContinuousOn f (Ici 0)) (hfS : KLP2012.SufficientlySmooth X f)
    (hfG : ∀ t > 0, Noba2018.Periodic.discountedGenerator X q f t ≤ 0)
    (hf' : ∀ t > 0, 1 ≤ deriv f t) :
    let A := fun t ω => classicalFrozenPaid X D x ω (θ ω) t
    let T := fun ω => Real.exp (-q * (θ ω : ℝ)) * f (x + X.X (θ ω) ω - A (θ ω) ω)
    let C := fun ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ),
      ENNReal.ofReal (Real.exp (-q*t)) ∂(dividendMeasure D ω)).toReal
    Integrable T P ∧ Integrable C P ∧ (∫ ω, T ω + C ω ∂P) ≤ f x := by
  letI : IsProbabilityMeasure P := X.isProbability
  let ε := fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)
  have he (m : ℕ) : 0 < ε m := by dsimp [ε]; positivity
  have he1 (m : ℕ) : ε m ≤ 1 := by
    dsimp [ε]
    rw [div_le_one (by positivity)]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa [ε,Function.comp_def,Nat.cast_succ] using
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
  have hAvg (m : ℕ) := classicalSmoothRightAverage X f q (ε m) (he m) hf0 hfM hfz hfC hfS hfG hf'
  choose μ g hprob hSupport hFormula hgs hgm hg0 hgz hgG hgd using hAvg
  have hCap (m : ℕ) := classicalCappedSmoothGeneratorTest X (g m) q (3*ε m) (ε m) R
     hq (by positivity) (he m).le hR0 (hgs m) (hgm m) (hg0 m) (hgz m) (hgd m) (hgG m)
  choose w G M hws hwm _ hwB hwLeft hwd hGC hGM hGneg hSmall using hCap
  let A := fun t ω => classicalFrozenPaid X D x ω (θ ω) t
  let y := fun ω => x + X.X (θ ω) ω - A (θ ω) ω
  let E := fun ω => Real.exp (-q * (θ ω : ℝ))
  let T := fun m ω => E ω * w m (y ω + ε m)
  let term := fun ω => E ω * f (y ω)
  let cash := fun ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ),
    ENNReal.ofReal (Real.exp (-q*t)) ∂(dividendMeasure D ω)).toReal
  change Integrable term P ∧ Integrable cash P ∧ (∫ ω, term ω + cash ω ∂P) ≤ f x
  have hB (m : ℕ) : Integrable (T m) P ∧ Integrable cash P ∧
        (∫ ω, T m ω + cash ω ∂P) ≤ w m (x+ε m) := by
    have H' := classicalStoppedSmoothBudgetOfGenerator X D x (ε m) R q (M m) hq
      (he m).le hD H hH θ hStop hHθ hθ hR (w m) (G m) ((hws m).differentiable (by norm_num))
      (hwm m) (hwd m) (hwB m) (hGC m) (hGM m) (hGneg m) (hSmall m)
    have hT (ω : Ω) : x + ε m + X.X (θ ω) ω - A (θ ω) ω = y ω + ε m := by
      dsimp only [y]
      ring
    simpa only [hT,T,cash,E,A,neg_mul] using H'
  have hfIntegrable (m : ℕ) (t : ℝ) : Integrable (fun s => f (t+s)) (μ m) := by
    letI : IsProbabilityMeasure (μ m) := hprob m
    exact integrableShiftOnCompact (μ m) (ε m) (2*ε m) t (hSupport m) f
      (truncatedContinuousHalfline f hfC hfz).1 hfC hfz
  obtain ⟨hAvgBounds,hAvgLim⟩ :=
    classicalShiftAverageLimit f hfM hfz hfC ε he hε μ hprob hSupport g hFormula hfIntegrable
  have hR' (ω : Ω) : y ω ≤ R := by
    have hA0 := (classicalFrozenPaidMonoCapV2 X D x R hD ω (θ ω) (hθ ω) (hR ω)).2 (θ ω)
    dsimp only [y,A]
    linarith [hR ω (θ ω) le_rfl,hA0.1]
  have hxR : x ≤ R := by
    have h := hR (Classical.choice (nonempty_of_isProbabilityMeasure P)) 0 (by positivity)
    simpa only [X.X_zero,add_zero] using h
  have hTeq (m : ℕ) (ω : Ω) : T m ω = E ω * g m (y ω+ε m) := by
    dsimp only [T]
    rw [hwLeft m _ (by linarith [hR' ω])]
  have hWeq (m : ℕ) : w m (x+ε m) = g m (x+ε m) :=
    hwLeft m _ (by linarith)
  have hTerminalB (m : ℕ) : ∀ᵐ ω ∂P, ‖T m ω‖ ≤ f (R+3) := by
    filter_upwards with ω
    rw [hTeq m ω,Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg (Real.exp_nonneg _) (hg0 m _))]
    have hE : E ω ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (θ ω).2)
    calc
      _ ≤ g m (y ω+ε m) := (mul_le_mul_of_nonneg_right hE (hg0 m _)).trans_eq (one_mul _)
      _ ≤ f (y ω+3*ε m) := (hAvgBounds m _).2
      _ ≤ f (R+3) := hfM (by linarith [hR' ω,he1 m])
  have hTerminalL : ∀ᵐ ω ∂P, Tendsto (fun m => T m ω) atTop (𝓝 (term ω)) := by
    filter_upwards with ω
    simpa only [hTeq,term] using (tendsto_const_nhds (x := E ω)).mul (hAvgLim (y ω))
  obtain ⟨hTerm,_,hIntLim⟩ := LoeffenRenaud2010.Bridges.real_dominated_path_budget_limits P
    T term (fun _ => f (R+3)) (integrable_const _) (fun m => (hB m).1.aestronglyMeasurable)
    hTerminalB hTerminalL
  have hCash := (hB 0).2.1
  refine ⟨hTerm,hCash,?_⟩
  rw [integral_add hTerm hCash]
  have hIneq (m : ℕ) : (∫ ω, T m ω ∂P) + (∫ ω, cash ω ∂P) ≤ w m (x+ε m) := by
    rw [← integral_add (hB m).1 hCash]
    exact (hB m).2.2
  exact le_of_tendsto_of_tendsto' (hIntLim.add tendsto_const_nhds)
    (by simpa only [hWeq] using hAvgLim x) hIneq
