-- Prove2me | solution 1 for HsVirial.testAxisIntersection_section_integral_eq_lens
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:54:42.070857+00:00
-- url     : https://prove2.me/submissions/29a348cc-f1a8-446a-9076-be89f95af798

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Theorems.hex_dc.hex_56.Thm_HsVirial_testSectionRadius_sq_integral
import Theorems.hex_c9.hex_08.Thm_HsVirial_hardSphereLens_eq_polynomial


set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution (s : ℝ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∫ t : ℝ, Real.pi * testSectionRadius s t ^ 2) =
      hardSphereLens s := by
  rw [integral_const_mul, testSectionRadius_sq_integral s hs0 hs1]
  have hshift :
      (∫ t in (s - 1)..(s / 2), 1 - (t - s) ^ 2) =
        ∫ t in (-1 : ℝ)..(-s / 2), 1 - t ^ 2 := by
     convert intervalIntegral.integral_comp_sub_right
       (f := fun t : ℝ => 1 - t ^ 2) s using 1 ; ring_nf
  rw [hshift]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
      (intervalIntegral.intervalIntegrable_pow 2),
    intervalIntegral.integral_sub intervalIntegrable_const
      (intervalIntegral.intervalIntegrable_pow 2)]
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const,
    integral_pow, integral_pow]
  rw [hardSphereLens_eq_polynomial]
  norm_num
  ring
end HsVirial
