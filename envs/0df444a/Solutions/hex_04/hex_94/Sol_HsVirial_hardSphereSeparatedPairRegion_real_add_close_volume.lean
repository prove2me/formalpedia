-- Prove2me | solution 1 for HsVirial.hardSphereSeparatedPairRegion_real_add_close_volume
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:43:18.068023+00:00
-- url     : https://prove2.me/submissions/5a76ad79-6a7a-434c-a11d-bc0b765ca9fd

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Theorems.hex_78.hex_8a.Thm_HsVirial_hardSphereSeparatedPairRegion_eq_product_sdiff_close
import Theorems.hex_a7.hex_e9.Thm_HsVirial_hardSphereClosePairRegion_subset_product
import Theorems.hex_c2.hex_a6.Thm_HsVirial_hardSphereSeparatedPairRegion_add_close_volume

set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution :
    (volume : Measure (HSPosition 3 × HSPosition 3)).real
        hardSphereSeparatedPairRegion +
      (volume : Measure (HSPosition 3 × HSPosition 3)).real
        hardSphereClosePairRegion = hardSphereKappa ^ 2 := by
  have hball :
      volume (ball (0 : HSPosition 3) 1) < ∞ := measure_ball_lt_top
  have hprod :
      volume (ball (0 : HSPosition 3) 1 ×ˢ ball (0 : HSPosition 3) 1) < ∞ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top hball hball
  have hsep :
      volume (hardSphereSeparatedPairRegion) ≠ ∞ :=
    (lt_of_le_of_lt
      (measure_mono (by
        rw [hardSphereSeparatedPairRegion_eq_product_sdiff_close]
        exact sdiff_subset)) hprod).ne
  have hclose : volume hardSphereClosePairRegion ≠ ∞ :=
    (lt_of_le_of_lt
      (measure_mono hardSphereClosePairRegion_subset_product) hprod).ne
  have h := congrArg ENNReal.toReal hardSphereSeparatedPairRegion_add_close_volume
  rw [ENNReal.toReal_add hsep hclose] at h
  have htotal :
      (volume : Measure (HSPosition 3 × HSPosition 3)).real
          (ball (0 : HSPosition 3) 1 ×ˢ ball (0 : HSPosition 3) 1) =
        hardSphereKappa ^ 2 := by
    change (volume (ball (0 : HSPosition 3) 1 ×ˢ
        ball (0 : HSPosition 3) 1)).toReal = _
    rw [Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul]
    rw [pow_two]
    rfl
  exact h.trans htotal
end HsVirial
