-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.finite_mean_far_negative_jump_envelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T13:17:33.747853+00:00
-- url     : https://prove2.me/submissions/83d8ee84-eea8-4d15-b4e5-0ab512c2ccff

import Theorems.hex_70.hex_94.Thm_LoeffenRenaud2010_Bridges_actual_shifted_finite_levy_tail
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (ν : Measure ℝ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hν : ∫⁻ y, ENNReal.ofReal (min 1 (y^2)) ∂ν < ⊤)
    (hmean : LoeffenRenaud2010.finiteMean ν) :
    ν (Iic (-δ)) < ⊤ ∧ IntegrableOn (fun y : ℝ => |y|) (Iic (-δ)) ν := by
  let μ := ν.restrict (Iio (-(δ/2)))
  have hb : 0 < δ/2 := by positivity
  have hh := (LoeffenRenaud2010.Bridges.actual_shifted_finite_levy_tail ν (δ/2) hb hν).1
  change (μ.map (fun y => y+δ/2)) univ < ⊤ at hh
  have hmap : Measurable (fun y : ℝ => y+δ/2) := measurable_id.add_const _
  rw [Measure.map_apply hmap MeasurableSet.univ,preimage_univ,
    show μ univ = ν (Iio (-(δ/2))) from Measure.restrict_apply_univ _] at hh
  have hFin : ν (Iic (-δ)) < ⊤ := (measure_mono
    (show Iic (-δ) ⊆ Iio (-(δ/2)) from fun y hy =>
      (mem_Iic.mp hy).trans_lt (by linarith))).trans_lt hh
  have hlargeNeg : IntegrableOn (fun y : ℝ => -y) (Iic (-1 : ℝ)) ν := by
    apply (lintegral_ofReal_ne_top_iff_integrable measurable_id.neg.aestronglyMeasurable ?_).mp
    · exact hmean.ne
    · filter_upwards [ae_restrict_mem (μ := ν) (measurableSet_Iic (a := (-1 : ℝ)))] with y hy
      exact neg_nonneg.mpr (le_trans hy (by norm_num))
  have hlarge : IntegrableOn (fun y : ℝ => |y|) (Iic (-1 : ℝ)) ν := by
    refine hlargeNeg.congr_fun ?_ measurableSet_Iic
    intro y hy
    exact (abs_of_nonpos (hy.trans (by norm_num))).symm
  have hmid : IntegrableOn (fun y : ℝ => |y|) (Ioc (-1 : ℝ) (-δ)) ν := by
    have hfi : ν (Ioc (-1 : ℝ) (-δ)) < ⊤ := (measure_mono Ioc_subset_Iic_self).trans_lt hFin
    refine (integrableOn_const (C := (1 : ℝ)) hfi.ne).mono' measurable_id.abs.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := ν) (measurableSet_Ioc (a := (-1 : ℝ)) (b := -δ))] with y hy
    rw [Real.norm_of_nonneg (abs_nonneg _),abs_of_nonpos (hy.2.trans (neg_nonpos.mpr hδ.le))]
    linarith [hy.1]
  refine ⟨hFin,?_⟩
  have hU : Iic (-1 : ℝ) ∪ Ioc (-1 : ℝ) (-δ) = Iic (-δ) := by
    ext x
    simp only [mem_union,mem_Iic,mem_Ioc]
    constructor
    · rintro (h|h)
      · exact h.trans (by linarith)
      · exact h.2
    · intro h
      by_cases H : x ≤ -1
      · exact Or.inl H
      · exact Or.inr ⟨lt_of_not_ge H,h⟩
  rw [← hU]
  exact hlarge.union hmid
