-- Prove2me | solution 1 for Noba2018.Periodic.verification_finite_horizon_of_smooth_hjb_budget
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:59:06.229218+00:00
-- url     : https://prove2.me/submissions/1b84366c-ab1b-49db-a303-b41ab383f696

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_79.hex_3f.Thm_Noba2018_Periodic_policy_measurability
import Theorems.hex_06.hex_7c.Thm_Noba2018_Periodic_one_sided_smooth_hjb_probability_average
import Theorems.hex_6a.hex_27.Thm_Noba2018_Periodic_periodicPositiveShiftAverageLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (f : ℝ → ℝ)
    (hzero : ∀ t < 0, f t = 0) (hNN : ∀ t, 0 ≤ f t)
    (hC : ContinuousOn f (Ici 0)) (hSmooth : KLP2012.SufficientlySmooth L f)
    (hHJB : ∀ t > 0, L.GeneratorIntegrable f t ∧ discountedGenerator L q f t+r*intervention f t ≤ 0) :
    let budget (g : ℝ → ℝ) (x : ℝ) (a : ℕ → Ω → ℝ) (H : ℝ≥0) : ℝ≥0∞ :=
      ∫⁻ ω, (∑' n, if T n ω ≤ H ∧ (T n ω : ℝ≥0∞) ≤ ruin L x T a ω then
        ENNReal.ofReal (Real.exp (-q*(T n ω : ℝ))*a n ω) else 0) +
      (if (H : ℝ≥0∞) < ruin L x T a ω then
        ENNReal.ofReal (Real.exp (-q*(H : ℝ))*g (reserve L x T a H ω)) else 0) ∂P
    (∀ g : ℝ → ℝ, ContDiff ℝ 2 g → (∀ t, 0 ≤ g t) →
      (∃ b > 0, ∀ t ≤ -b, g t = 0) →
      (∀ t ≥ 0, L.GeneratorIntegrable g t ∧ discountedGenerator L q g t+r*intervention g t ≤ 0) →
      ∀ x ≥ 0, ∀ a : ℕ → Ω → ℝ, IsPolicy L x T a → ∀ H : ℝ≥0,
        budget g x a H ≤ ENNReal.ofReal (g x)) →
    ∀ x ≥ 0, ∀ a : ℕ → Ω → ℝ, IsPolicy L x T a → ∀ H : ℝ≥0,
      budget f x a H ≤ ENNReal.ofReal (f x) := by
  dsimp only
  intro hBudget x hx a ha H
  let ε (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have he (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have he0 : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, Nat.cast_add, Nat.cast_one,Function.comp_def] using
      (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 1)
  choose μ g hprob hSupport hFormula hSC hNeg hNonneg hG using fun n =>
    one_sided_smooth_hjb_probability_average L q r (ε n) hT.1 (he n) f hzero hNN hC hSmooth
      (fun t ht => (hHJB t ht).2)
  have hMf : Measurable f := by
    have Hf := hC.measurable_piecewise (g := fun _ : ℝ => (0:ℝ)) continuousOn_const measurableSet_Ici
    have e : (Ici (0:ℝ)).piecewise f (fun _ => 0) = f := by
      funext t
      by_cases ht : 0 ≤ t
      · simp [ht]
      · simp [ht,hzero t (lt_of_not_ge ht)]
    rwa [e] at Hf
  have hLim (t : ℝ) (ht : 0 ≤ t) : Tendsto (fun n => g n t) atTop (𝓝 (f t)) := by
    simp_rw [hFormula]
    exact periodicPositiveShiftAverageLimit f hMf hC ε he he0 μ hprob hSupport t ht
  let U := reserve L x T a
  let τ := ruin L x T a
  let S (ω : Ω) : ℝ≥0∞ := ∑' n, if T n ω ≤ H ∧ (T n ω : ℝ≥0∞) ≤ τ ω then
    ENNReal.ofReal (Real.exp (-q*(T n ω : ℝ))*a n ω) else 0
  let K (j : ℝ → ℝ) (ω : Ω) : ℝ≥0∞ :=
    S ω+(if (H : ℝ≥0∞) < τ ω then ENNReal.ofReal (Real.exp (-q*(H : ℝ))*j (U H ω)) else 0)
  have hm := policy_measurability L hL r T hT x a ha
  have hUm : Measurable (U H) := hm.2.2.1.comp (measurable_const.prodMk measurable_id)
  have hτm : Measurable τ := hm.2.2.2.1
  have hSm : Measurable S := by
    apply Measurable.tsum
    intro n
    have hTn := hT.2.1 n
    have hTC : Measurable (fun ω => (T n ω : ℝ)) := measurable_coe_nnreal_real.comp hTn
    exact Measurable.ite ((measurableSet_le hTn measurable_const).inter
      (measurableSet_le (measurable_coe_nnreal_ennreal.comp hTn) hτm))
      (((measurable_const.mul hTC).exp.mul (ha.1 n)).ennreal_ofReal) measurable_const
  have hKm (n : ℕ) : Measurable (K (g n)) :=
    hSm.add (Measurable.ite (measurableSet_lt measurable_const hτm)
      ((measurable_const.mul ((hSC n).continuous.measurable.comp hUm)).ennreal_ofReal) measurable_const)
  have hKlim (ω : Ω) : Tendsto (fun n => K (g n) ω) atTop (𝓝 (K f ω)) := by
    by_cases h : (H : ℝ≥0∞) < τ ω
    · have hp : 0 ≤ U H ω := by
        by_contra! hU
        have hle : τ ω ≤ (H : ℝ≥0∞) := iInf_le_of_le H (iInf_le_of_le hU le_rfl)
        exact h.not_ge hle
      simpa only [K,if_pos h,Function.comp_def] using
        ((ENNReal.continuous_ofReal.tendsto _).comp ((hLim (U H ω) hp).const_mul
          (Real.exp (-q*(H : ℝ))))).const_add (S ω)
    · simpa only [K,if_neg h] using (tendsto_const_nhds (x := S ω+0))
  have hb (n : ℕ) : (∫⁻ ω, K (g n) ω ∂P) ≤ ENNReal.ofReal (g n x) :=
    hBudget (g n) (hSC n) (hNonneg n) ⟨3*ε n,by have := he n; positivity,hNeg n⟩ (hG n) x hx a ha H
  change (∫⁻ ω, K f ω ∂P) ≤ ENNReal.ofReal (f x)
  calc
    _ = ∫⁻ ω, liminf (fun n => K (g n) ω) atTop ∂P :=
      lintegral_congr fun ω => (hKlim ω).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ ω, K (g n) ω ∂P) atTop := lintegral_liminf_le hKm
    _ ≤ liminf (fun n => ENNReal.ofReal (g n x)) atTop := liminf_le_liminf (Eventually.of_forall hb)
    _ = _ := by simpa only [Function.comp_def] using ((ENNReal.continuous_ofReal.tendsto _).comp (hLim x hx)).liminf_eq
