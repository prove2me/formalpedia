-- Prove2me | solution 1 for Kyprianou.Ch09.Games.truncatedExpNegMomentFromCDFV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T01:21:39.245704+00:00
-- url     : https://prove2.me/submissions/314e71f7-3b50-4209-b9b7-e5b3e089d25a

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set
set_option autoImplicit false

/-- Truncated layer integration for the exponential of the all-time
infimum depth. The weak CDF retains the possible atom at zero. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (M : Ω → ℝ) (hm : Measurable M) (hn : ∀ᵐ w ∂P, 0 ≤ M w)
    (a : ℝ) (ha : 0 ≤ a) :
    (∫ w, max (Real.exp (-M w)-Real.exp (-a)) 0 ∂P) =
      ∫ t in Ioc (0 : ℝ) a, Real.exp (-t) * P.real {w | M w ≤ t} := by
  let μ := volume.restrict (Ioc (0:ℝ) a)
  let s := {p : Ω × ℝ | M p.1 ≤ p.2}
  let f := fun p : Ω × ℝ => Real.exp (-p.2)
  let k := s.indicator f
  have hs : MeasurableSet s := measurableSet_le (hm.comp measurable_fst) measurable_snd
  have hF : Integrable f (P.prod μ) :=
    ((integrableOn_exp_neg_Ioi 0).mono_set Ioc_subset_Ioi_self).comp_snd P
  have hK : Integrable k (P.prod μ) := hF.indicator hs
  have hLeft : ∀ᵐ w ∂P, (∫ t, k (w,t) ∂μ) = max (Real.exp (-M w)-Real.exp (-a)) 0 := by
    filter_upwards [hn] with w hw
    have ht : (fun t => k (w,t)) = (Ici (M w)).indicator (fun t => Real.exp (-t)) := by
      funext t
      rfl
    rw [ht, integral_indicator measurableSet_Ici]
    change (∫ t, Real.exp (-t) ∂(volume.restrict (Ioc (0:ℝ) a)).restrict (Ici (M w))) = _
    rw [Measure.restrict_restrict measurableSet_Ici]
    have he : (Ici (M w) ∩ Ioc (0:ℝ) a : Set ℝ) =ᵐ[volume] Ioc (M w) a := by
      filter_upwards [(Ioi_ae_eq_Ici (a := M w)).symm] with t ht
      apply propext
      change (t ∈ Ici (M w) ∩ Ioc (0:ℝ) a) ↔ t ∈ Ioc (M w) a
      change (M w ≤ t) = (M w < t) at ht
      rw [Set.mem_inter_iff]
      change (M w ≤ t ∧ 0 < t ∧ t ≤ a) ↔ M w < t ∧ t ≤ a
      rw [ht]
      exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hw.trans_lt h.1,h.2⟩⟩
    rw [setIntegral_congr_set he]
    rcases le_or_gt (M w) a with h | h
    · rw [max_eq_left (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg h)))]
      have hI := intervalIntegral.integral_interval_add_Ioi
        (integrableOn_exp_neg_Ioi (M w)) (integrableOn_exp_neg_Ioi a)
      rw [intervalIntegral.integral_of_le h, integral_exp_neg_Ioi, integral_exp_neg_Ioi] at hI
      linarith
    · rw [Ioc_eq_empty (not_lt.mpr h.le),setIntegral_empty,
        max_eq_right (sub_nonpos.mpr (Real.exp_le_exp.mpr (neg_le_neg h.le)))]
  have hRight (t : ℝ) :
      (∫ w, k (w,t) ∂P) = Real.exp (-t) * P.real {w | M w ≤ t} := by
    have ht : (fun w => k (w,t)) =
        {w | M w ≤ t}.indicator (fun _ => Real.exp (-t)) := by
      funext w
      rfl
    rw [ht, integral_indicator_const _ (measurableSet_le hm measurable_const)]
    simp [smul_eq_mul,mul_comm]
  rw [← integral_congr_ae hLeft]
  have hswa := integral_integral_swap (f := fun w t => k (w,t)) hK
  simpa only [hRight] using hswa
