-- Prove2me | solution 1 for truncatedNegativeLargeJumpMomentV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:51:47.842798+00:00
-- url     : https://prove2.me/submissions/c6d541f4-04c4-4bac-9fff-1385caa534aa

import Definitions.hex_b9.hex_82.Def_Kyprianou_Ch07_EricksonIIDCriteria
import Definitions.hex_0e.hex_b8.Def_Kyprianou_Ch07_LevyTailTestsV2
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch07
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution
    (Pi : Measure Real) (u : Real) (hu : 1 < u) :
    let F := Pi.restrict {z : Real | 1 ≤ |z|}
    iidNegativeTruncatedMean F u = F (Iio 0) + negativeIntegratedTailV2 Pi u := by
  classical
  let C := {z : Real | 1 ≤ |z|}
  let F := Pi.restrict C
  let f (x : Real) := min (max 0 (-x)) u
  have hC : MeasurableSet C := measurableSet_le measurable_const measurable_id.abs
  have hf : Measurable f := (measurable_const.max measurable_id.neg).min measurable_const
  have hfn : ∀ x, 0 ≤ f x := fun _ => le_min (le_max_left _ _) (by linarith)
  change (∫⁻ x, ENNReal.ofReal (f x) ∂ F) = F (Iio 0) + _
  rw [lintegral_eq_lintegral_meas_lt F (Eventually.of_forall hfn) hf.aemeasurable]
  let g (t : Real) := F {x : Real | t < f x}
  change (∫⁻ t in Ioi (0:Real),g t) = F (Iio 0) + _
  let A := Ioo (0:Real) 1
  let B := Ioo (1:Real) u
  let m (t : Real) := (A.indicator (fun _ => F (Iio 0))) t +
    (B.indicator (fun t => Pi (Iio (-t)))) t
  have hneV : ∀ᵐ t : Real ∂ (volume : Measure Real), t ≠ (1:Real) := by
    rw [ae_iff]
    simp
  have hAE : g =ᵐ[volume.restrict (Ioi (0:Real))] m := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi,
      ae_mono (Measure.restrict_le_self (s := Ioi (0:Real))) hneV] with t ht hne
    have ht0 : 0 < t := ht
    rcases lt_or_gt_of_ne hne with ht1 | ht1
    · have he : {x : Real | t < f x} = Iio (-t) := by
        ext x
        change t < min (max 0 (-x)) u ↔ x < -t
        rw [lt_min_iff,lt_max_iff]
        constructor
        · rintro ⟨h | h,_⟩ <;> linarith
        · intro h
          exact ⟨Or.inr (by linarith),ht1.trans hu⟩
      have hEq : Iio (-t) ∩ C = Iio 0 ∩ C := by
        ext x
        constructor
        · rintro ⟨hx,hc⟩
          change x < -t at hx
          exact ⟨show x < 0 by linarith,hc⟩
        · rintro ⟨hx,hc⟩
          show x < -t ∧ x ∈ C
          change x < 0 at hx
          have hc' : 1 ≤ |x| := hc
          rw [abs_of_neg hx] at hc'
          exact ⟨by linarith,hc⟩
      simp [g,m,A,B,ht0,ht1,not_lt_of_ge ht1.le,he, F,Measure.restrict_apply measurableSet_Iio,hEq]
    · by_cases htu : t < u
      · have he : {x : Real | t < f x} = Iio (-t) := by
          ext x
          change t < min (max 0 (-x)) u ↔ x < -t
          rw [lt_min_iff,lt_max_iff]
          constructor
          · rintro ⟨h | h,_⟩ <;> linarith
          · intro h
            exact ⟨Or.inr (by linarith),htu⟩
        have hsub : Iio (-t) ⊆ C := by
          intro x hx
          have hx' : x < -t := hx
          change 1 ≤ |x|
          rw [abs_of_neg (by linarith)]
          linarith
        simp [g,m,A,B,ht0,ht1,not_lt_of_ge ht1.le,htu,he,F,
          Measure.restrict_apply measurableSet_Iio,inter_eq_left.mpr hsub]
      · have he : {x : Real | t < f x} = ∅ := by
          ext x
          simp [f,lt_min_iff,htu]
        simp [g,m,A,B,ht1,not_lt_of_ge ht1.le,htu,he]
  rw [lintegral_congr_ae hAE]
  have hmono : Monotone (fun t : Real => Pi (Iio t)) := fun _ _ h => measure_mono (Iio_subset_Iio h)
  have hm : Measurable (fun t : Real => Pi (Iio (-t))) :=
    hmono.measurable.comp measurable_id.neg
  rw [show m = (fun t => A.indicator (fun _ : Real => F (Iio 0)) t +
      B.indicator (fun t => Pi (Iio (-t))) t) from rfl,
    lintegral_add_left (measurable_const.indicator measurableSet_Ioo) _,
    lintegral_indicator measurableSet_Ioo, lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
  have ha : A ∩ Ioi (0:Real) = A := inter_eq_left.mpr fun _ h => h.1
  have hb : B ∩ Ioi (0:Real) = B := inter_eq_left.mpr fun _ h => lt_trans (by norm_num) h.1
  rw [ha,hb,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  have hvol : volume A = 1 := by norm_num [A,Real.volume_Ioo]
  rw [hvol,mul_one]
  rfl

