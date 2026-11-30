-- Prove2me | solution 1 for Kyprianou.Ch05.levyNullRangeAtomlessZeroPolarV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:21:23.057493+00:00
-- url     : https://prove2.me/submissions/953bce23-19d0-46bf-b0d5-253343741abf

import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Theorems.hex_5c.hex_f7.Thm_Kyprianou_Ch05_isLevyProcess_completion
import Theorems.hex_96.hex_36.Thm_Kyprianou_Ch05_levyCoordinateMeasurableCompletion
import Theorems.hex_20.hex_e8.Thm_Kyprianou_Ch03_completedNaturalFiltrationExistsV1
import Theorems.hex_87.hex_8c.Thm_Kyprianou_Ch05_levyDiscountedHitBoundAndCoverV1
import Theorems.hex_44.hex_50.Thm_Kyprianou_Ch05_levyCompactRangeTightV1
import Theorems.hex_05.hex_a5.Thm_Kyprianou_Ch05_levyDiscountedHitDecayV1
import Theorems.hex_78.hex_e4.Thm_Kyprianou_Ch05_levyDiscountedHitSupermultiplicativeV1
import Theorems.hex_14.hex_91.Thm_Kyprianou_Ch05_levyRegularCountableHitLimitV1
import Theorems.hex_e0.hex_7e.Thm_Kyprianou_Ch05_levyIrregularCountableHitLimitV1
import Theorems.hex_2b.hex_be.Thm_Kyprianou_Ch05_levyDiscountedNearZeroMeanV1
import Theorems.hex_45.hex_dd.Thm_Kyprianou_Ch05_discountedHitClusterTrichotomyV1
import Theorems.hex_2a.hex_82.Thm_Kyprianou_Ch05_discountedHitNearZeroHighValueV1
import Theorems.hex_58.hex_01.Thm_Kyprianou_Ch05_discountedHitZeroFromClusterDataV1
import Theorems.hex_a5.hex_ed.Thm_Kyprianou_Ch05_discountedHitPayoffZeroImpliesNullV1
import Theorems.hex_f8.hex_df.Thm_Kyprianou_Ch05_levyDiscountedHitPathRepresentationV1
import Theorems.hex_e0.hex_62.Thm_Kyprianou_Ch05_discountedHitMeanMeasurableV1
import Theorems.hex_e9.hex_1e.Thm_Kyprianou_Ch02_aemeasurableWholePathOfIsLevyProcessV1
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Complete the probability space and apply the discounted hitting criterion. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hAtom : ∀ t : ℝ≥0, 0 < t → ∀ x : ℝ, P {ω | X t ω = x} = 0)
    (hRange : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      volume (closure ((fun t => X t ω) '' Icc 0 T)) = 0) :
    P {ω | ∃ t : ℝ≥0, 0 < t ∧ X t ω = 0} = 0 := by
  let Q := P.completion
  let Y (t : ℝ≥0) (w : NullMeasurableSpace Ω P) := X t w
  haveI : IsProbabilityMeasure Q := ⟨show P Set.univ = 1 from measure_univ⟩
  have hY : IsLevyProcess Y Q := Kyprianou.Ch05.isLevyProcess_completion P X hX
  have hmY : ∀ t, Measurable (Y t) :=
    Kyprianou.Ch05.levyCoordinateMeasurableCompletion P X hX
  obtain ⟨F, hF⟩ := Kyprianou.Ch03.completedNaturalFiltrationExistsV1 Q Y hmY
  have hR : ∀ᵐ w ∂Q, ∀ T : ℝ≥0,
      volume (closure ((fun t => Y t w) '' Icc 0 T)) = 0 := by
    change ∀ᵐ w ∂P, ∀ T : ℝ≥0,
      volume (closure ((fun t => X t w) '' Icc 0 T)) = 0
    exact hRange
  let H (z : ℝ) := ∫⁻ w, ⨆ t : Ioi (0 : ℝ≥0),
    if Y t w = z then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂Q
  let h (z : ℝ) := (H z).toReal
  have hH : ∀ z, H z = ∫⁻ w, ⨆ t : Ioi (0 : ℝ≥0),
      if Y t w = z then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂Q :=
    fun _ => rfl
  obtain ⟨hB, hC⟩ := Kyprianou.Ch05.levyDiscountedHitBoundAndCoverV1 Q Y hY hR H hH
  have ht (z : ℝ) : H z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hB z)
  have ho (z : ℝ) : ENNReal.ofReal (h z) = H z := ENNReal.ofReal_toReal (ht z)
  have hb (z : ℝ) : h z ∈ Icc (0 : ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg, by simpa [h] using
      (ENNReal.toReal_le_toReal (ht z) ENNReal.one_ne_top).mpr (hB z)⟩
  obtain ⟨g, hg, he⟩ := Kyprianou.Ch05.levyDiscountedHitPathRepresentationV1 Q Y hY F hF
  have hHm : Measurable H := by
    simpa only [hH] using Kyprianou.Ch05.discountedHitMeanMeasurableV1 Q Y
      (Kyprianou.Ch02.aemeasurableWholePathOfIsLevyProcessV1 Q Y hY) g hg he
  have hmul (x y : ℝ) : h x * h y ≤ h (x + y) := by
    rw [show h x * h y = (H x * H y).toReal from ENNReal.toReal_mul.symm]
    exact (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (ht x) (ht y)) (ht _)).mpr
      (Kyprianou.Ch05.levyDiscountedHitSupermultiplicativeV1 Q F Y hY hF H hH x y)
  have hdec (a r : ℝ) (ha : 0 < a) (hr : r ≠ 0) :
      ∃ k : ℕ, 0 < k ∧ h ((k : ℝ) * r) < a := by
    obtain ⟨R, hR'⟩ := Kyprianou.Ch05.levyDiscountedHitDecayV1 Q Y H hH
      (Kyprianou.Ch05.levyCompactRangeTightV1 Q Y hY) a ha
    obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (R / |r|))
    have hk0 : (0 : ℝ) < k := (le_max_left _ _).trans_lt hk
    have hkr : R < |(k : ℝ) * r| := by
      rw [abs_mul, abs_of_nonneg hk0.le]
      exact (div_lt_iff₀ (abs_pos.mpr hr)).mp ((le_max_right _ _).trans_lt hk)
    refine ⟨k, by exact_mod_cast hk0, ?_⟩
    exact (ENNReal.toReal_lt_toReal (ht _) ENNReal.ofReal_ne_top).mpr
      (hR' _ hkr) |>.trans_eq (ENNReal.toReal_ofReal ha.le)
  have hcover (a : ℝ) (ha : 0 < a) : ∃ C : Set ℝ, IsClosed C ∧ volume C = 0 ∧
      ∀ x, a ≤ h x → |x| ∈ C := by
    obtain ⟨C, hc, hz, hp⟩ := hC a ha
    exact ⟨C, hc, hz, fun x hx => hp x (by
      rw [← ho x]; exact ENNReal.ofReal_le_ofReal hx)⟩
  let s (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)
  have hs : Tendsto s atTop (nhds 0) := by
    apply NNReal.tendsto_coe.mp
    have hh : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [s, NNReal.coe_div, NNReal.coe_one, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_zero] using hh
  let Z (n : ℕ) (w : NullMeasurableSpace Ω P) := -Y (s n) w
  have hZn : ∀ᵐ w ∂Q, ∀ n, Z n w ≠ 0 := by
    apply ae_all_iff.mpr
    intro n
    have hp : 0 < s n := by simp [s]
    have hz : Q {w | Y (s n) w = 0} = 0 := by
      change P {w : Ω | X (s n) w = 0} = 0
      exact hAtom (s n) hp 0
    exact ae_iff.mpr (by simpa [Z] using hz)
  have hZc : ∀ᵐ w ∂Q, Tendsto (fun n => Z n w) atTop (nhds 0) := by
    filter_upwards [hY.cadlag_ae] with w hw
    have hc := (hw 0).1
    have he : Ici (0 : ℝ≥0) = univ := eq_univ_of_forall fun t => (show 0 ≤ t from zero_le)
    rw [he, continuousWithinAt_univ] at hc
    simpa [Z, hY.start_zero] using (hc.tendsto.comp hs).neg
  have hnear (a ε : ℝ) (ha : 0 < a) (ha0 : a < h 0) (hε : 0 < ε) :
      ∃ r : ℝ, r ≠ 0 ∧ |r| < ε ∧ a ≤ h r := by
    apply Kyprianou.Ch05.discountedHitNearZeroHighValueV1 Q h hb Z
      (fun n => by
        simp only [ho, Z]
        exact hHm.comp (hmY (s n)).neg)
      hZn hZc a ha ha0 ?_ ε hε
    simpa only [ho, Z] using
      Kyprianou.Ch05.levyDiscountedNearZeroMeanV1 Q F Y hY hF H hH s hs
  let R (y : ℕ → ℝ) : Prop :=
    Q {w | (⨅ n : ℕ, Kyprianou.Ch03.firstHittingTime Y {y n} w) = 0} = 1
  have hcl (h0 : 0 < h 0) :=
    Kyprianou.Ch05.discountedHitClusterTrichotomyV1 h hb h0 R
      (fun y hy hy0 hr b hl =>
        Kyprianou.Ch05.levyRegularCountableHitLimitV1 Q F Y hY hF H hH y hy hy0 hr b hl)
      (fun y hy hy0 hr b c hc hl hb' =>
        Kyprianou.Ch05.levyIrregularCountableHitLimitV1 Q F Y hY hF H hH y hy hy0 hr b c hc hl hb')
  have hz := Kyprianou.Ch05.discountedHitZeroFromClusterDataV1 h hb hmul hdec hcover hnear hcl
  have hHz : H 0 = 0 := by rw [← ho 0, hz, ENNReal.ofReal_zero]
  have hpay := ((hg.comp (measurable_const.prodMk
    (measurable_pi_lambda _ hmY))).aemeasurable).congr (he 0)
  have hres := Kyprianou.Ch05.discountedHitPayoffZeroImpliesNullV1 Q Y 0 hpay hHz
  change P {w : Ω | ∃ t : ℝ≥0, 0 < t ∧ X t w = 0} = 0 at hres
  exact hres
