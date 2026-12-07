-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.reciprocal_clock_shifts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T02:16:36.668321+00:00
-- url     : https://prove2.me/submissions/1bbf7394-7900-4402-b6fe-57832b740b36

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Group.MeasurableEquiv

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

private theorem shift_positive_time_lintegral (f : Time → Mass) (a r : Time) :
    (∫⁻ v in Icc (0 : ℝ) ((a+r : Time) : ℝ), f v.toNNReal ∂(volume : Measure ℝ)) =
      (∫⁻ v in Icc (0 : ℝ) (a : ℝ), f v.toNNReal ∂(volume : Measure ℝ)) +
        ∫⁻ v in Icc (0 : ℝ) (r : ℝ), f (a+v.toNNReal) ∂(volume : Measure ℝ) := by
  let g (v : ℝ) := f v.toNNReal
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.addLeft (a : ℝ)
  have he : MeasurePreserving e volume volume := measurePreserving_add_left volume (a : ℝ)
  have hI : e ⁻¹' Ioc (a : ℝ) ((a+r : Time) : ℝ) = Ioc (0 : ℝ) (r : ℝ) := by
    ext v
    change ((a : ℝ) < (a : ℝ)+v ∧ (a : ℝ)+v ≤ ((a+r : Time) : ℝ)) ↔ (0 < v ∧ v ≤ (r : ℝ))
    rw [NNReal.coe_add]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  have H := he.setLIntegral_comp_preimage_emb e.measurableEmbedding g
    (Ioc (a : ℝ) ((a+r : Time) : ℝ))
  rw [hI] at H
  have hConv : (∫⁻ v in Ioc (0 : ℝ) (r : ℝ), g (e v) ∂(volume : Measure ℝ)) =
      ∫⁻ v in Ioc (0 : ℝ) (r : ℝ), f (a+v.toNNReal) ∂(volume : Measure ℝ) := by
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro v hv
    change f (((a : ℝ)+v).toNNReal) = _
    rw [Real.toNNReal_add a.coe_nonneg hv.1.le,Real.toNNReal_coe]
  have hAr : (a : ℝ) ≤ ((a+r : Time) : ℝ) := by simp
  have hDisj : Disjoint (Icc (0 : ℝ) (a : ℝ)) (Ioc (a : ℝ) ((a+r : Time) : ℝ)) :=
    disjoint_left.2 fun _ hv hv' => hv'.1.not_ge hv.2
  change (∫⁻ v in Icc (0 : ℝ) ((a+r : Time) : ℝ), g v ∂(volume : Measure ℝ)) = _
  rw [← Icc_union_Ioc_eq_Icc a.coe_nonneg hAr,Measure.restrict_union hDisj measurableSet_Ioc,lintegral_add_measure,
    ← H,hConv,Measure.restrict_congr_set Ioc_ae_eq_Icc]

theorem solution (X : Time → ℝ) (a r : Time) :
    Clock.reciprocal (fun t (_ : Unit) => X t) () (a+r) =
      Clock.reciprocal (fun t (_ : Unit) => X t) () a +
        Clock.reciprocal (fun t (_ : Unit) => X (a+t)) () r := by
  exact shift_positive_time_lintegral (fun t => Clock.positiveReciprocal (X t)) a r
