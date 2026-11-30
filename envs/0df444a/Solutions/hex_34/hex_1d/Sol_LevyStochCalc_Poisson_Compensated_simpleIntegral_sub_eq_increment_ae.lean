-- Prove2me | solution 1 for LevyStochCalc.Poisson.Compensated.simpleIntegral_sub_eq_increment_ae
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T09:19:17.720263+00:00
-- url     : https://prove2.me/submissions/fb615ddf-73b6-49bd-88f2-79787a0e0ad1

import Theorems.hex_fc.hex_65.Thm_LevyStochCalc_Poisson_Compensated_compensated_condExp_future_eq_zero
import Theorems.hex_e0.hex_9f.Thm_LevyStochCalc_Poisson_Compensated_martingale_simpleIntegral_compensated
import Theorems.hex_05.hex_70.Thm_LevyStochCalc_Poisson_Compensated_simpleIntegral_term_condExp_compensated
import Theorems.hex_7e.hex_9f.Thm_LevyStochCalc_Poisson_Compensated_timeRect_subset

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Clamped compensator and increment boxes of the compensated simple integral

The compensator `∫₀ᵗ ∫_E |φ(s,e)|² ν(de) ds` of the quadratic variation in its explicit
clamped form `∑_i ν̂(timeRect i t) · ξᵢ²`, the a.e. decomposition of the increment
`simpleIntegral t − simpleIntegral s` over the increment rectangles
`timeRect i t \ timeRect i s` (each a clean box `Ioc a b ×ˢ Aᵢ`), and the box-level moment
identities behind the set-level isometry: independence of a future box increment from the
past, the weighted diagonal second moment, the vanishing of the weighted off-diagonal cross
terms, and cross-integrability of two compensated masses.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace LevyStochCalc.Poisson.Compensated

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v} [MeasurableSpace E]

/-! ### Clamped compensator

The compensator of the quadratic variation, `∫₀ᵗ ∫_E |φ(s,e)|² ν(de) ds`, in its
explicit clamped form `∑_i (referenceIntensity ν (timeRect i t)) · ξᵢ²`. -/

/-! ### Increment decomposition

The increment `simpleIntegral t − simpleIntegral s` decomposes (a.e.) over the
increment rectangles `timeRect i t \ timeRect i s`, the basis for the set-level
quadratic-variation isometry. -/


theorem _root_.solution
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure E} [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure P ν)
    {T : ℝ} (φ : SimplePredictable Ω E ν T) {s t : ℝ} (hst : s ≤ t) :
    (fun ω => simpleIntegral N φ t ω - simpleIntegral N φ s ω)
      =ᵐ[P] fun ω => ∑ i : Fin φ.N,
        φ.ξ i ω * N.compensated (φ.timeRect i t \ φ.timeRect i s) ω := by
  have h_per_term : ∀ i : Fin φ.N,
      (fun ω => N.compensated (φ.timeRect i t) ω) =ᵐ[P]
        fun ω => N.compensated (φ.timeRect i s) ω
          + N.compensated (φ.timeRect i t \ φ.timeRect i s) ω := by
    intro i
    have hsub := timeRect_subset φ i hst
    have hmeas_s : MeasurableSet (φ.timeRect i s) := by
      rw [SimplePredictable.timeRect]; exact measurableSet_Ioc.prod (φ.A_measurable i)
    have hmeas_t : MeasurableSet (φ.timeRect i t) := by
      rw [SimplePredictable.timeRect]; exact measurableSet_Ioc.prod (φ.A_measurable i)
    have hmeas_d : MeasurableSet (φ.timeRect i t \ φ.timeRect i s) := hmeas_t.diff hmeas_s
    have hunion : φ.timeRect i s ∪ (φ.timeRect i t \ φ.timeRect i s) = φ.timeRect i t :=
      Set.union_sdiff_cancel hsub
    have hdisj : Disjoint (φ.timeRect i s) (φ.timeRect i t \ φ.timeRect i s) :=
      Set.disjoint_left.mpr (fun x hx hxd => hxd.2 hx)
    have hfin_d : LevyStochCalc.Poisson.referenceIntensity ν
        (φ.timeRect i t \ φ.timeRect i s) ≠ ⊤ :=
      ne_top_of_le_ne_top (referenceIntensity_timeRect_ne_top φ i t)
        (measure_mono Set.sdiff_subset)
    have h := compensated_union_ae N hmeas_s hmeas_d hdisj
      (referenceIntensity_timeRect_ne_top φ i s) hfin_d
    rwa [hunion] at h
  have h_all : ∀ᵐ ω ∂P, ∀ i : Fin φ.N,
      N.compensated (φ.timeRect i t) ω = N.compensated (φ.timeRect i s) ω
        + N.compensated (φ.timeRect i t \ φ.timeRect i s) ω :=
    (MeasureTheory.ae_all_iff).mpr h_per_term
  filter_upwards [h_all] with ω hω
  unfold simpleIntegral
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hω i]; ring
/-! ### Set-level quadratic-variation isometry

The increment squares onto the increment boxes; off-diagonal cross terms vanish
(independence + zero mean), and diagonal terms give the box intensities
(independence + `compensated_second_moment`). -/

end LevyStochCalc.Poisson.Compensated
