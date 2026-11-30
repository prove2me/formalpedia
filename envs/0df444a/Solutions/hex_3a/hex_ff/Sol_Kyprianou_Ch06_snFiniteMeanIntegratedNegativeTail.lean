-- Prove2me | solution 1 for Kyprianou.Ch06.snFiniteMeanIntegratedNegativeTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:47:43.473152+00:00
-- url     : https://prove2.me/submissions/47a121ec-54b1-4f2d-9465-1b0674b3a076

import Theorems.hex_56.hex_c9.Thm_Kyprianou_Ch06_Bridges_tripletToPublished
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_ea.hex_ab.Thm_Kyprianou_Ch03_momentMarginalLargeSmallFactorizationV1
import Theorems.hex_ac.hex_5e.Thm_Kyprianou_Ch03_momentLargeJumpLawCriterionV1
import Theorems.hex_9b.hex_35.Thm_Kyprianou_Ch03_momentSubmulProductSumIffV1
import Theorems.hex_78.hex_11.Thm_Kyprianou_Ch03_momentSubmulLightLawIntegrableV1
import Theorems.hex_0f.hex_74.Thm_Kyprianou_Ch03_momentLightMarginalExpAbsV1
import Theorems.hex_6c.hex_70.Thm_AvramDividend_Classical_original_negative_tail_unweighted_layercake
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 ProbabilityTheory Set
/-- Finite first moment of the large-jump component and its integrated negative tail. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b mu : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hX : IsRealLevyProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu)
    (hNoPositiveJumps : nu (Set.Ioi 0) = 0)
    (hMean : Integrable (X 1) P ∧
      (∫ omega, X 1 omega ∂P) = mu ∧ 0 < mu) :
    ((∫⁻ x in Set.Iio (-1 : Real),
      nu (Set.Iio x) ∂volume) < ⊤) := by
  let Z : NNReal → Omega → ℝ := fun t w => if t = 0 then 0 else X t w
  have hZeq : ∀ᵐ w ∂P, ∀ t, Z t w = X t w := by
    filter_upwards [hX.2.1] with w hw
    intro t
    by_cases ht : t = 0
    · simp [Z, ht, hw]
    · simp [Z, ht]
  have hZlaw := Kyprianou.Ch06.Bridges.realLevySourceToPublished P X hX
  obtain ⟨T, hb, hs2, hnu, hLK⟩ :=
    Kyprianou.Ch06.Bridges.tripletToPublished P X b sigma2 nu hX.1 hTriplet
  have hZLK (t : NNReal) (xi : ℝ) :
      charFun (P.map (Z t)) xi =
        Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent T xi) := by
    rw [Measure.map_congr (show Z t =ᵐ[P] X t from hZeq.mono (fun w hw => hw t))]
    exact hLK t xi
  let g : ℝ → ℝ := fun x => 1 + |x|
  have hg : Kyprianou.Ch03.IsSubmultiplicative g := by
    refine ⟨fun x => by dsimp [g]; positivity, 1, by norm_num, ?_⟩
    intro x y
    dsimp [g]
    have hab : |x + y| ≤ |x| + |y| := abs_le.mpr ⟨by linarith [neg_le_abs x, neg_le_abs y], by linarith [le_abs_self x, le_abs_self y]⟩
    nlinarith [hab, mul_nonneg (abs_nonneg x) (abs_nonneg y)]
  have hgm : Measurable g := by fun_prop
  have hgb : ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, ∀ x : ℝ, |x| ≤ R → g x ≤ M := by
    intro R hR
    exact ⟨1+R, fun x hx => by dsimp [g]; linarith⟩
  have h1 : (0 : NNReal) < 1 := by norm_num
  obtain ⟨A, B, hA, hB, heq, hm, hn⟩ :=
    Kyprianou.Ch03.momentMarginalLargeSmallFactorizationV1 P Z hZlaw T hZLK 1 h1
  letI : IsProbabilityMeasure A := hA
  letI : IsProbabilityMeasure B := hB
  have hlight : Integrable g B :=
    Kyprianou.Ch03.momentSubmulLightLawIntegrableV1 B g hg hgm hgb
      (fun a ha => Kyprianou.Ch03.momentLightMarginalExpAbsV1 T 1 h1 B hn a ha)
  have hlarge := Kyprianou.Ch03.momentLargeJumpLawCriterionV1 T 1 h1 A hm g hg hgm
  have hsum := Kyprianou.Ch03.momentSubmulProductSumIffV1 A B g hg hgm hlight
  have hcoord : AEMeasurable (Z 1) P := by simpa [Z] using (hX.1 1).aemeasurable
  have hmoment : Integrable (fun w => g (Z 1 w)) P := by
    simpa [g, Z] using (integrable_const (1 : ℝ)).add hMean.1.abs
  have hmap : Integrable g (P.map (Z 1)) :=
    (integrable_map_measure hgm.aestronglyMeasurable hcoord).mpr hmoment
  rw [heq] at hmap
  have hl := hlarge.mp (hsum.mp hmap)
  rw [hnu] at hl
  let Q : Measure ℝ := nu.restrict {x : ℝ | 1 ≤ |x|}
  have hfin : (∫⁻ y, ‖g y‖ₑ ∂Q) < ⊤ := by
    exact hasFiniteIntegral_iff_enorm.mp hl.hasFiniteIntegral
  have hneg : nu (Ici 0) = 0 := by
    have hu : Ici (0 : ℝ) = Ioi 0 ∪ {0} := by
      ext y
      simp [le_iff_lt_or_eq, eq_comm]
    rw [hu]
    apply le_antisymm _ bot_le
    calc
      nu (Ioi 0 ∪ {0}) ≤ nu (Ioi 0) + nu {0} := measure_union_le _ _
      _ = 0 := by rw [hNoPositiveJumps, hTriplet.1, add_zero]
  have hQneg : Q (Ici 0) = 0 := by
    apply le_antisymm _ bot_le
    exact (Measure.restrict_le_self (μ := nu) (s := {x : ℝ | 1 ≤ |x|}) (Ici 0)).trans (le_of_eq hneg)
  have hfinQ : (∫⁻ y : ℝ, ENNReal.ofReal (-y) ∂Q) < ⊤ := by
    apply lt_of_le_of_lt _ hfin
    apply lintegral_mono
    intro y
    change ENNReal.ofReal (-y) ≤ ‖g y‖ₑ
    rw [Real.enorm_eq_ofReal (show 0 ≤ g y by dsimp [g]; positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [g]
    linarith [neg_le_abs y]
  have htail : ∀ x : ℝ, x < -1 → Q (Iio x) = nu (Iio x) := by
    intro x hx
    change nu.restrict {y : ℝ | 1 ≤ |y|} (Iio x) = nu (Iio x)
    rw [Measure.restrict_apply measurableSet_Iio, inter_eq_left.mpr]
    intro y hy
    have hy' : y < -1 := hy.trans hx
    change 1 ≤ |y|
    rw [abs_of_neg (by linarith)]
    linarith
  have hmTail : Measurable (fun x : ℝ => Q (Iio x)) :=
    (show Monotone (fun x : ℝ => Q (Iio x)) from
      fun _ _ hab => measure_mono (Iio_subset_Iio hab)).measurable
  have hchange := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage
    (s := Iio (0 : ℝ)) measurableSet_Iio hmTail
  have hpre : (fun t : ℝ => -t) ⁻¹' Iio (0 : ℝ) = Ioi 0 := by ext t; simp
  rw [hpre] at hchange
  calc
    (∫⁻ x in Iio (-1 : ℝ), nu (Iio x) ∂volume) =
        ∫⁻ x in Iio (-1 : ℝ), Q (Iio x) ∂volume := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
      exact (htail x hx).symm
    _ ≤ ∫⁻ x in Iio (0 : ℝ), Q (Iio x) ∂volume :=
      lintegral_mono_set (Iio_subset_Iio (by norm_num))
    _ = ∫⁻ t in Ioi (0 : ℝ), Q (Iio (-t)) ∂volume := hchange.symm
    _ = ∫⁻ y : ℝ, ENNReal.ofReal (-y) ∂Q :=
      (AvramDividend.Classical.original_negative_tail_unweighted_layercake Q hQneg).symm
    _ < ⊤ := hfinQ
