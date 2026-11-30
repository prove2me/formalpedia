-- Prove2me | solution 1 for Annulus.relWidthMeasure_plank_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:18:20.788197+00:00
-- url     : https://prove2.me/submissions/3a935cf5-8fac-4f0f-8716-6dcf2735832f

module
public import Mathlib
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
public import Theorems.hex_0e.hex_43.Thm_Annulus_relWidthMeasure_carrier_eq_coordSlab
public import Theorems.hex_e9.hex_b3.Thm_P2M_Annulus_relWidthMeasure_coordSlab__f867d7c3d09b

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution (P : Plank) :
    relWidthMeasure P.carrier ≤ ENNReal.ofReal (P.width / 2) := by
  rw [relWidthMeasure_carrier_eq_coordSlab, relWidthMeasure_coordSlab']
  calc ENNReal.ofReal (1 / 2) * volume (Ioo (-1 : ℝ) 1 ∩ Icc P.a P.b)
      ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (P.b - P.a) := by
        gcongr
        exact (measure_mono inter_subset_right).trans (by rw [Real.volume_Icc])
    _ = ENNReal.ofReal (P.width / 2) := by
        rw [← ENNReal.ofReal_mul (by norm_num), Plank.width]
        congr 1; ring
end Annulus
