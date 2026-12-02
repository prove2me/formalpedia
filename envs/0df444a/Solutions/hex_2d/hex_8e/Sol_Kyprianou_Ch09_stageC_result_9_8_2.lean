-- Prove2me | solution 2 for Kyprianou.Ch09.stageC_result_9_8
-- status  : ACCEPTED   (disprove)
-- author  : @pageman
-- created : 2026-12-01T10:00:45.207023+00:00
-- url     : https://prove2.me/submissions/de7f0b27-a85b-4410-a0e5-fbaf84891f8a

/-
  SOLUTION FILE — platform DISPROOF submission for card stageC_result_9_8
  (https://prove2.me/theorems/2d8eedbd-d5a3-4de8-b0d3-5597a74ac443).

  Machine-checked countermodel to the published function-form statement
  B1.lemma98_appellMeanValue_Statement (Definitions.Def_Kyprianou_Ch09_AppellSource,
  hypothesis family B1.IsAppellUpTo built on the pointwise equation
  deriv (Q (k+1)) x = (k+1) * Q k x). Lean's `deriv` returns the junk value 0
  at points of non-differentiability, so a point-spike of Q (k+1) at a zero of
  Q k preserves every hypothesis and breaks the conclusion.

  Countermodel: Omega = Bool with the fair measure, n = 2, Y = 0 w.p. 1/2 and
  2 w.p. 1/2, Q_0 = 1, Q_1 = x - 1 (zero at x = 1), Q_2 = x^2 - 2x punctured
  at x = 1 with a spike of size 5 (the genuine Appell Q_2 for this Y — an
  earlier draft's x^2 - 2 does NOT satisfy the ladder). Centring holds:
  E[Q_1(Y)] = 0, E[Q_2(Y)] = 0. At x = 1: E[Q_2(1+Y)] = 1/2*5 + 1/2*3 = 4,
  but x^2 = 1 — the identity fails.

  sorry-free; axioms subseteq [propext, Classical.choice, Quot.sound].
  Local parity: Lean v4.33.1 + Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
-/
import Mathlib
import Definitions.hex_a8.hex_7e.Def_Kyprianou_Ch09_AppellSource
set_option autoImplicit false
open MeasureTheory Polynomial Filter
open scoped Topology NNReal ENNReal

namespace Kyprianou.Ch09.DisproofRecord

/-- Fair two-point probability space. -/
noncomputable def Pbool : Measure Bool :=
  ((1 : ℝ≥0∞) / 2) • Measure.dirac true + ((1 : ℝ≥0∞) / 2) • Measure.dirac false

instance : IsProbabilityMeasure Pbool where
  measure_univ := by
    simp only [Pbool]
    simp
    exact ENNReal.inv_two_add_inv_two

/-- Two-point law: Y = 0 with mass 1/2, Y = 2 with mass 1/2. -/
def Ybool : Bool → ℝ := fun b => if b then (0 : ℝ) else 2

theorem Ybool_measurable : Measurable Ybool := by
  intro s _
  by_cases h0 : (0 : ℝ) ∈ s <;> by_cases h2 : (2 : ℝ) ∈ s
  · have h : Ybool ⁻¹' s = Set.univ := by
      ext b; cases b <;> simp [Ybool, h0, h2]
    rw [h]; exact MeasurableSet.univ
  · have h : Ybool ⁻¹' s = {true} := by
      ext b; cases b <;> simp [Ybool, h0, h2]
    rw [h]; exact measurableSet_singleton true
  · have h : Ybool ⁻¹' s = {false} := by
      ext b; cases b <;> simp [Ybool, h0, h2]
    rw [h]; exact measurableSet_singleton false
  · have h : Ybool ⁻¹' s = ∅ := by
      ext b; cases b <;> simp [Ybool, h0, h2]
    rw [h]; exact MeasurableSet.empty

theorem Ybool_nonneg : ∀ᵐ ω ∂Pbool, 0 ≤ Ybool ω :=
  Filter.Eventually.of_forall (fun b => by
    cases b <;> simp [Ybool])

theorem Ybool_moment : Integrable (fun ω => (Ybool ω) ^ 2) Pbool := by
  have h1 : Integrable (fun ω => (Ybool ω) ^ 2) (Measure.dirac true) :=
    integrable_dirac (by simp [Ybool])
  have h2 : Integrable (fun ω => (Ybool ω) ^ 2) (Measure.dirac false) :=
    integrable_dirac (by simp [Ybool])
  have hc : ((1 : ℝ≥0∞) / 2) ≠ ∞ := by norm_num
  exact (h1.smul_measure hc).add_measure (h2.smul_measure hc)

/-- The spiked family: Q_0 = 1, Q_1 = x - 1, and for k >= 2 the genuine
Appell polynomial Q_k = x^2 - 2x with a spike of size 5 at x = 1 (the zero
of Q_1). -/
noncomputable def counterQ : ℕ → ℝ → ℝ := fun k x =>
  if k = 0 then (1 : ℝ)
  else if k = 1 then x - 1
  else if x = 1 then (5 : ℝ) else x ^ 2 - 2 * x

theorem counterQ0 : ∀ x : ℝ, counterQ 0 x = 1 := by
  intro x; simp [counterQ]

theorem counterQ1 : ∀ x : ℝ, counterQ 1 x = x - 1 := by
  intro x; simp [counterQ]

theorem counterQ2 : ∀ x : ℝ, counterQ 2 x = if x = 1 then (5 : ℝ) else x ^ 2 - 2 * x := by
  intro x; simp [counterQ]

theorem counterQ2_eventually_punct :
    counterQ 2 =ᶠ[𝓝[≠] (1 : ℝ)] (fun z => z ^ 2 - 2 * z) := by
  filter_upwards [eventually_mem_nhdsWithin] with z hz
  rw [counterQ2, if_neg (show z ≠ 1 from hz)]

theorem counterQ2_not_diff : ¬ DifferentiableAt ℝ (counterQ 2) 1 := by
  intro h
  have hcont : ContinuousAt (counterQ 2) 1 := h.continuousAt
  have hseq : Filter.Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) Filter.atTop
      (𝓝 1) := by
    have h1 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1' : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) + 1) Filter.atTop
        (𝓝 ((0 : ℝ) + 1)) := h1.add_const 1
    rw [show ((0 : ℝ) + 1) = 1 from by norm_num] at h1'
    refine h1'.congr' (Filter.Eventually.of_forall (fun n => ?_))
    ring
  have hval : ∀ n : ℕ, counterQ 2 ((1 : ℝ) + 1 / ((n : ℝ) + 1))
      = ((1 : ℝ) + 1 / ((n : ℝ) + 1)) ^ 2
        - 2 * ((1 : ℝ) + 1 / ((n : ℝ) + 1)) := by
    intro n
    rw [counterQ2, if_neg (show (1 : ℝ) + 1 / ((n : ℝ) + 1) ≠ 1 from by
      intro hcon
      have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have hzero : (1 : ℝ) / ((n : ℝ) + 1) = 0 := by linarith
      exact absurd hzero (ne_of_gt hpos))]
  have h51 : counterQ 2 1 = 5 := by simp [counterQ2]
  have h5 : Filter.Tendsto (fun n : ℕ => counterQ 2 ((1 : ℝ) + 1 / ((n : ℝ) + 1)))
      Filter.atTop (𝓝 5) := by
    have h5' : Filter.Tendsto (fun n : ℕ => counterQ 2 ((1 : ℝ) + 1 / ((n : ℝ) + 1)))
      Filter.atTop (𝓝 (counterQ 2 1)) := hcont.tendsto.comp hseq
    rw [h51] at h5'
    exact h5'
  have hval' : (fun n : ℕ => counterQ 2 ((1 : ℝ) + 1 / ((n : ℝ) + 1)))
      =ᶠ[Filter.atTop] (fun n : ℕ => ((1 : ℝ) + 1 / ((n : ℝ) + 1)) ^ 2
        - 2 * ((1 : ℝ) + 1 / ((n : ℝ) + 1))) :=
    Filter.Eventually.of_forall (fun n => hval n)
  have hlim : Filter.Tendsto (fun n : ℕ => ((1 : ℝ) + 1 / ((n : ℝ) + 1)) ^ 2
      - 2 * ((1 : ℝ) + 1 / ((n : ℝ) + 1))) Filter.atTop (𝓝 ((1 : ℝ) ^ 2 - 2 * 1)) := by
    have hc2 : Continuous (fun z : ℝ => z ^ 2 - 2 * z) := by continuity
    exact hc2.continuousAt.tendsto.comp hseq
  have hcon : (5 : ℝ) = (1 : ℝ) ^ 2 - 2 * 1 :=
    tendsto_nhds_unique (h5.congr' hval') hlim
  exact absurd hcon (by norm_num)

theorem counterQ1_deriv : ∀ x : ℝ, deriv (counterQ 1) x = (1 : ℝ) * counterQ 0 x := by
  intro x
  have h1 : counterQ 1 = fun x => x - 1 := funext counterQ1
  rw [h1, counterQ0]
  simp

theorem counterQ2_deriv : ∀ x : ℝ, deriv (counterQ 2) x = (2 : ℝ) * counterQ 1 x := by
  intro x
  by_cases hx : x = 1
  · subst hx
    rw [deriv_zero_of_not_differentiableAt counterQ2_not_diff, counterQ1]
    norm_num
  · have he : counterQ 2 =ᶠ[𝓝 x] (fun z => z ^ 2 - 2 * z) := by
      have hopen : IsOpen ({x | x ≠ (1 : ℝ)}) := isOpen_ne
      filter_upwards [hopen.eventually_mem hx] with z hz
      simp only [counterQ, if_neg (by norm_num : ¬ ((2 : ℕ) = 0)),
        if_neg (by norm_num : ¬ ((2 : ℕ) = 1)), if_neg hz]
    have h1 := hasDerivAt_pow 2 x
    have h2 : HasDerivAt (fun z : ℝ => 2 * z) 2 x :=
      by simpa using HasDerivAt.const_mul 2 (hasDerivAt_id x)
    have h1 := hasDerivAt_pow 2 x
    have h2 : HasDerivAt (fun z : ℝ => 2 * z) 2 x :=
      by simpa using HasDerivAt.const_mul 2 (hasDerivAt_id x)
    have hd2 : HasDerivAt ((fun z : ℝ => z ^ 2) - fun z : ℝ => 2 * z)
        ((2 : ℝ) * x ^ (2 - 1) - 2) x := h1.sub h2
    have hHd2 := hd2.congr_of_eventuallyEq he
    rw [hHd2.deriv, counterQ1]
    ring

/-- Integral against the fair two-point measure. -/
theorem integral_Pbool {f : Bool → ℝ} (hf : Measurable f) :
    (∫ ω, f ω ∂Pbool) = ((1 : ℝ) / 2) * f true + ((1 : ℝ) / 2) * f false := by
  have hint : Integrable f Pbool := by
    have hdirac : ∀ b : Bool, Integrable f (Measure.dirac b) := fun b =>
      integrable_dirac (by simp)
    have hc : ((1 : ℝ≥0∞) / 2) ≠ ∞ := by norm_num
    exact (hdirac true).smul_measure hc |>.add_measure ((hdirac false).smul_measure hc)
  have hdirac : ∀ b : Bool, Integrable f (Measure.dirac b) := fun b =>
    integrable_dirac (by simp)
  have hc : ((1 : ℝ≥0∞) / 2) ≠ ∞ := by norm_num
  rw [Pbool, integral_add_measure ((hdirac true).smul_measure hc)
      ((hdirac false).smul_measure hc),
    integral_smul_measure, integral_smul_measure]
  simp

theorem counterFamily : B1.IsAppellUpTo Pbool Ybool 2 counterQ := by
  refine ⟨counterQ0, ?_, ?_⟩
  · intro k hk x
    cases k with
    | zero =>
      simpa only [Nat.cast_add, Nat.cast_zero, Nat.cast_one, Nat.add_zero, zero_add] using
        counterQ1_deriv x
    | succ k =>
      have hk1 : k = 0 := by omega
      subst hk1
      rw [show (((1 : ℕ) : ℝ) + 1 : ℝ) = 2 from by norm_num]
      exact counterQ2_deriv x
  · intro k hk _
    by_cases hk1 : k = 1
    · subst hk1
      refine ⟨?_, ?_⟩
      · have hmeas : Measurable (fun ω => counterQ 1 (Ybool ω)) := by
          have h1 : counterQ 1 = fun x => x - 1 := funext counterQ1
          rw [h1]
          exact Ybool_measurable.sub measurable_const
        refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
        have hb : ∀ ω : Bool, ‖counterQ 1 (Ybool ω)‖ ≤ (1 : ℝ) := by
          intro ω; cases ω <;> norm_num [Ybool, counterQ1]
        exact Filter.Eventually.of_forall hb
      · have h1' : counterQ 1 = fun x => x - 1 := funext counterQ1
        rw [h1']
        show ∫ ω, Ybool ω - (1:ℝ) ∂Pbool = 0
        rw [integral_Pbool (f := fun ω => Ybool ω - (1:ℝ))
          (Ybool_measurable.sub measurable_const)]
        simp [Ybool]
        norm_num
    · have hk2 : k = 2 := by omega
      subst hk2
      have hval : ∀ ω : Bool, counterQ 2 (Ybool ω) = 0 := by
        intro ω; cases ω <;> norm_num [counterQ2, Ybool]
      have hmeas : Measurable (fun ω => counterQ 2 (Ybool ω)) := by
        have heq : (fun ω => counterQ 2 (Ybool ω)) = fun _ => (0 : ℝ) := funext hval
        rw [heq]
        exact measurable_const
      refine ⟨Integrable.of_bound hmeas.aestronglyMeasurable 2 ?_, ?_⟩
      · have hb : ∀ ω : Bool, ‖counterQ 2 (Ybool ω)‖ ≤ (2 : ℝ) := by
          intro ω; rw [hval ω]; cases ω <;> norm_num [Ybool]
        exact Filter.Eventually.of_forall hb
      · rw [integral_Pbool hmeas]
        simp [hval]

/-- The conclusion fails at x = 1: the shift x + Y hits the spike. -/
theorem counterFail :
    (∫ ω, counterQ 2 ((1 : ℝ) + Ybool ω) ∂Pbool) ≠ (1 : ℝ) ^ 2 := by
  have hval : ∀ ω : Bool, counterQ 2 ((1 : ℝ) + Ybool ω)
      = if (1 : ℝ) + Ybool ω = 1 then (5 : ℝ)
        else ((1 : ℝ) + Ybool ω) ^ 2 - 2 * ((1 : ℝ) + Ybool ω) :=
    fun ω => counterQ2 ((1 : ℝ) + Ybool ω)
  have hv1 : counterQ 2 (1 + Ybool true) = 5 := by
    rw [counterQ2, if_pos (show (1 : ℝ) + Ybool true = 1 from by simp [Ybool])]
  have hv2 : counterQ 2 (1 + Ybool false) = 3 := by
    rw [counterQ2, if_neg (show (1 : ℝ) + Ybool false ≠ 1 from by simp [Ybool])]
    simp [Ybool]
    norm_num
  have hmeas : Measurable (fun ω => counterQ 2 ((1 : ℝ) + Ybool ω)) := by
    intro s hs
    by_cases h5 : (5 : ℝ) ∈ s <;> by_cases h3 : (3 : ℝ) ∈ s
    · have hpre : (fun ω => counterQ 2 ((1 : ℝ) + Ybool ω)) ⁻¹' s = Set.univ := by
        ext b; cases b <;> simp [hv1, hv2, h5, h3]
      rw [hpre]; exact MeasurableSet.univ
    · have hpre : (fun ω => counterQ 2 ((1 : ℝ) + Ybool ω)) ⁻¹' s = {true} := by
        ext b; cases b <;> simp [hv1, hv2, h5, h3]
      rw [hpre]; exact measurableSet_singleton true
    · have hpre : (fun ω => counterQ 2 ((1 : ℝ) + Ybool ω)) ⁻¹' s = {false} := by
        ext b; cases b <;> simp [hv1, hv2, h5, h3]
      rw [hpre]; exact measurableSet_singleton false
    · have hpre : (fun ω => counterQ 2 ((1 : ℝ) + Ybool ω)) ⁻¹' s = ∅ := by
        ext b; cases b <;> simp [hv1, hv2, h5, h3]
      rw [hpre]; exact MeasurableSet.empty
  rw [integral_Pbool hmeas, hv1, hv2]
  norm_num

/-- The published card statement is FALSE: the countermodel refutes it. -/
theorem not_published_lemma98 :
    ¬ B1.lemma98_appellMeanValue_Statement Pbool := by
  intro h
  exact counterFail (h Ybool Ybool_measurable 2 (by norm_num) Ybool_nonneg
    Ybool_moment counterQ counterFamily 1)

end Kyprianou.Ch09.DisproofRecord

/-- Platform disproof solution — the published function-form statement is
FALSE: the machine-checked point-spike countermodel refutes it. -/
theorem solution :
    ¬ (∀ {Ω : Type} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure P],
        Kyprianou.Ch09.B1.lemma98_appellMeanValue_Statement P) := by
  intro h
  exact Kyprianou.Ch09.DisproofRecord.not_published_lemma98
    (h (P := Kyprianou.Ch09.DisproofRecord.Pbool))
