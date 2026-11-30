-- Prove2me | solution 1 for LevyStochCalc.Poisson.Compensated.diagonal_increment_sq
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T09:19:14.490528+00:00
-- url     : https://prove2.me/submissions/89f9afef-713c-4a1f-871a-aadac26ba8d9

import Theorems.hex_fc.hex_65.Thm_LevyStochCalc_Poisson_Compensated_compensated_condExp_future_eq_zero
import Theorems.hex_71.hex_7e.Thm_LevyStochCalc_Poisson_Compensated_compensated_second_moment
import Theorems.hex_db.hex_98.Thm_LevyStochCalc_Poisson_Compensated_indepFun_past_compensated_box
import Theorems.hex_e0.hex_9f.Thm_LevyStochCalc_Poisson_Compensated_martingale_simpleIntegral_compensated
import Theorems.hex_05.hex_70.Thm_LevyStochCalc_Poisson_Compensated_simpleIntegral_term_condExp_compensated
import Theorems.hex_42.hex_da.Thm_LevyStochCalc_Poisson_Compensated_timeRect_sdiff_eq_box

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

/-! ### Set-level quadratic-variation isometry

The increment squares onto the increment boxes; off-diagonal cross terms vanish
(independence + zero mean), and diagonal terms give the box intensities
(independence + `compensated_second_moment`). -/


theorem _root_.solution
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure E} [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure P ν)
    (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (hℱ : IsPoissonFiltration N ℱ)
    {T : ℝ} (φ : SimplePredictable Ω E ν T) (i : Fin φ.N) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (h_adapt_i : @MeasureTheory.StronglyMeasurable Ω ℝ _
      (ℱ (φ.partition i.castSucc)) (φ.ξ i))
    {g : Ω → ℝ} (hg : @MeasureTheory.StronglyMeasurable Ω ℝ _
      (ℱ s) g)
    (h_genuine : max s (min (φ.partition i.castSucc) t) < max s (min (φ.partition i.succ) t)) :
    ∫ ω, (g ω * (φ.ξ i ω) ^ 2) * (N.compensated (φ.timeRect i t \ φ.timeRect i s) ω) ^ 2 ∂P
      = (∫ ω, g ω * (φ.ξ i ω) ^ 2 ∂P)
          * (LevyStochCalc.Poisson.referenceIntensity ν
              (φ.timeRect i t \ φ.timeRect i s)).toReal := by
  set pc := φ.partition i.castSucc with hpc
  set ps := φ.partition i.succ with hps
  set a := max s (min pc t) with ha_def
  set b := max s (min ps t) with hb_def
  have ha_nn : 0 ≤ a := hs.trans (le_max_left _ _)
  -- genuine ⟹ pc ≤ t ⟹ pc ≤ a.
  have hpc_le_t : pc ≤ t := by
    by_contra h; push Not at h
    have hps_gt : pc < ps := φ.partition_strictMono Fin.castSucc_lt_succ
    rw [ha_def, hb_def, min_eq_right h.le, min_eq_right (h.le.trans hps_gt.le)] at h_genuine
    exact lt_irrefl _ h_genuine
  have hpc_le_a : pc ≤ a := by rw [ha_def, min_eq_left hpc_le_t]; exact le_max_right _ _
  have hbox : φ.timeRect i t \ φ.timeRect i s = Set.Ioc a b ×ˢ φ.A i :=
    timeRect_sdiff_eq_box φ i hst
  have hbox_meas : MeasurableSet (Set.Ioc a b ×ˢ φ.A i) := measurableSet_Ioc.prod (φ.A_measurable i)
  have hbox_fin : LevyStochCalc.Poisson.referenceIntensity ν (Set.Ioc a b ×ˢ φ.A i) ≠ ⊤ :=
    referenceIntensity_Ioc_prod_ne_top (φ.A_finite i)
  -- `g·ξᵢ²` is `ℱ_a`-measurable.
  have hf_meas : @MeasureTheory.StronglyMeasurable Ω ℝ _ (ℱ.seq a)
      (fun ω => g ω * (φ.ξ i ω) ^ 2) := by
    have hg_a := hg.mono (ℱ.mono (le_max_left s (min pc t)))
    have hξ_a := h_adapt_i.mono (ℱ.mono hpc_le_a)
    exact hg_a.mul (by simpa [pow_two, Pi.mul_def] using hξ_a.mul hξ_a)
  -- Independence of `g·ξᵢ²` and `Ñ(box)`.
  have h_indep : ProbabilityTheory.IndepFun (fun ω => g ω * (φ.ξ i ω) ^ 2)
      (fun ω => N.compensated (Set.Ioc a b ×ˢ φ.A i) ω) P :=
    indepFun_past_compensated_box N ℱ hℱ ha_nn h_genuine (φ.A_measurable i) (φ.A_finite i) hf_meas
  have h_indep_sq : ProbabilityTheory.IndepFun (fun ω => g ω * (φ.ξ i ω) ^ 2)
      (fun ω => (N.compensated (Set.Ioc a b ×ˢ φ.A i) ω) ^ 2) P :=
    h_indep.comp measurable_id (measurable_id.pow_const 2)
  rw [hbox]
  rw [h_indep_sq.integral_fun_mul_eq_mul_integral
    (by
      have hg_m : Measurable g := (hg.mono (ℱ.le' s)).measurable
      exact (hg_m.mul ((φ.ξ_measurable i).pow_const 2)).aestronglyMeasurable)
    (((ENNReal.measurable_toReal.comp
      (N.measurable_eval hbox_meas)).sub_const _).pow_const 2).aestronglyMeasurable]
  rw [compensated_second_moment N hbox_meas hbox_fin]
end LevyStochCalc.Poisson.Compensated
