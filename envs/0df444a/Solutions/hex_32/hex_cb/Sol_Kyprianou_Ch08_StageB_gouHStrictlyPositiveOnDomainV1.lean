-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.gouHStrictlyPositiveOnDomainV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:38:56.874907+00:00
-- url     : https://prove2.me/submissions/f1f94c08-888f-461d-bed7-5dd257101dfd

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Filter Set Topology Kyprianou.Ch08
open scoped ENNReal
set_option autoImplicit false

theorem solution (ψ : ℝ → ℝ) (r ν x : ℝ) (hI : HIsIntegrable ψ r ν x) :
    0 < Htransform ψ r ν x := by
  let f := fun u : ℝ =>
    Real.exp (x*u-(1/r)*(∫ v in (0 : ℝ)..u, ψ v/v))*u^(ν-1)
  have hp (u : ℝ) (hu : 0 < u) : 0 < f u :=
    mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hu _)
  have hpos : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] f :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi).mono
      (fun u hu => (hp u hu).le)
  unfold Htransform
  apply (integral_pos_iff_support_of_nonneg_ae hpos hI.2.2).mpr
  have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support f := fun u hu => (hp u hu.1).ne'
  have hn : 0 < (volume.restrict (Ioi (0 : ℝ))) (Ioo (0 : ℝ) 1) := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self, Real.volume_Ioo, sub_zero]
    exact ENNReal.ofReal_pos.mpr zero_lt_one
  exact hn.trans_le (measure_mono hsub)
