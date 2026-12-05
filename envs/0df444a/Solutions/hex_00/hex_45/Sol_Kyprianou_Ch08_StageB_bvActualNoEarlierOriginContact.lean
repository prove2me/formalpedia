-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.bvActualNoEarlierOriginContact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:31:50.459305+00:00
-- url     : https://prove2.me/submissions/db613165-02b9-4698-be09-001f4474077a

import Theorems.hex_2d.hex_d2.Thm_Kyprianou_Ch08_StageB_exponentialInfimumDepthCDFContinuousPositive
import Theorems.hex_18.hex_d2.Thm_Kyprianou_Ch08_StageB_fixedReserveAndShiftedInfimumDepthProduct
import Theorems.hex_e6.hex_77.Thm_Kyprianou_Ch08_StageB_positiveDiagonalNullOfIndependentContinuousCDF
import Theorems.hex_33.hex_2c.Thm_Kyprianou_Ch08_StageB_noZeroBeforeStrictRuinOfShiftedInfimumNull
import Theorems.hex_c8.hex_d5.Thm_Kyprianou_Ch04_exercise41PositiveDepartureV7
import Mathlib.Analysis.SpecificLimits.Basic

open Filter MeasureTheory ProbabilityTheory Set AvramDividend.Classical
  Kyprianou.Ch08 Kyprianou.Ch08.StageB TopologicalSpace
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

/-- In the actual bounded-variation source, first strict ruin is no
    later than any positive-time visit to zero. -/
theorem solution {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    (X : SpectrallyNegativeLevy P F)
    (hBV : X.BoundedVariation) (hd : 0 < X.drift)
    (D : SpectrallyNegativeModel Ω P)
    (hEq : ∀ᵐ w ∂P, ∀ t, X.X t w = D.X t w) :
    ∀ᵐ w ∂P, ∀ t : ℝ≥0, 0 < t → X.X t w = 0 →
      tauMinus X.X 0 w ≤ (t : WithTop ℝ≥0) := by
  classical
  let μ : Measure ℝ := expMeasure 1
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure zero_lt_one
  have hμ (a b : ℝ) (ha : 0 < a) (hab : a < b) : 0 < μ (Ioo a b) := by
    let d := (a+b)/2
    have had : a < d := by dsimp [d]; linarith
    have hdb : d < b := by dsimp [d]; linarith
    have hd0 : 0 ≤ d := ha.le.trans had.le
    have hs : Ioc a d ⊆ Ioo a b := fun _ hx => ⟨hx.1, hx.2.trans_lt hdb⟩
    refine lt_of_lt_of_le ?_ (measure_mono hs)
    rw [← measure_cdf μ, StieltjesFunction.measure_Ioc,
      cdf_expMeasure_eq (show (0 : ℝ) < 1 from zero_lt_one),
      cdf_expMeasure_eq (show (0 : ℝ) < 1 from zero_lt_one),
      if_pos hd0, if_pos ha.le, ENNReal.ofReal_pos]
    have he : Real.exp (-(1*d)) < Real.exp (-(1*a)) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith
  let δ : ℕ → ℝ≥0 := fun n => 1 / ((n : ℝ≥0)+1)
  have hδpos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδ : Tendsto δ atTop (𝓝 0) := NNReal.tendsto_coe.mp (by
    simp only [δ, NNReal.coe_div, NNReal.coe_one, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_zero]; exact tendsto_one_div_add_atTop_nhds_zero_nat)
  have hDep := Kyprianou.Ch04.exercise41PositiveDepartureV7 P F X hBV hd
  have hInitial : ∀ᵐ w ∂P, ∃ e : ℝ≥0, 0 < e ∧
      ∀ t : ℝ≥0, 0 < t → t < e → 0 < X.X t w := by
    filter_upwards [hDep] with w hw
    simpa only [zero_add] using hw 0 (X.X_zero w)
  let B : ℕ → Set (Ω × ℝ) := fun n =>
      {p | 0 < X.X (δ n) p.1 ∧
        sInf {y : ℝ | ∃ u : ℝ≥0, u ≤ p.2.toNNReal ∧
          y = X.X (δ n + u) p.1 - X.X (δ n) p.1} = -X.X (δ n) p.1}
  have hPosDiag (n : ℕ) : MeasurableSet (B n) ∧ (P.prod μ) (B n) = 0 := by
    let A : Ω × ℝ → ℝ := fun p => -sInf {y : ℝ | ∃ t : ℝ≥0,
      t ≤ p.2.toNNReal ∧ y = X.X t p.1}
    let C : Ω × ℝ → ℝ := fun p => -sInf {y : ℝ | ∃ t : ℝ≥0,
      t ≤ p.2.toNNReal ∧ y = X.X (δ n+t) p.1 - X.X (δ n) p.1}
    obtain ⟨hmA, hmC, hLaw⟩ := fixedReserveAndShiftedInfimumDepthProduct X (δ n) μ
    have hU : Measurable fun p : Ω × ℝ => X.X (δ n) p.1 :=
      ((X.adapted (δ n)).mono (F.le _) le_rfl).comp measurable_fst
    have hU' : Measurable fun p : Ω × ℝ => (X.X (δ n) p.1,C p) :=
      hU.prodMk hmC
    have hB : B n = {p | 0 < X.X (δ n) p.1 ∧ X.X (δ n) p.1 = C p} := by
      ext p
      simp only [B, C, mem_setOf_eq]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨h₁, by linarith⟩
    rw [hB]
    refine ⟨(measurableSet_lt measurable_const hU).inter (measurableSet_eq_fun hU hmC), ?_⟩
    haveI : IsProbabilityMeasure ((P.prod μ).map A) :=
      Measure.isProbabilityMeasure_map hmA.aemeasurable
    exact positiveDiagonalNullOfIndependentContinuousCDF (P.prod μ)
      (fun p : Ω × ℝ => (X.X (δ n) p.1,C p)) hU'
      (P.map (X.X (δ n))) ((P.prod μ).map A) hLaw
      (exponentialInfimumDepthCDFContinuousPositive P X D hEq 1 zero_lt_one)
  have hBefore := noZeroBeforeStrictRuinOfShiftedInfimumNull
    P μ hμ X.X δ hδpos hδ hInitial (fun n => (hPosDiag n).1) (fun n => (hPosDiag n).2)
  simpa only [tauMinus,neg_zero] using hBefore
