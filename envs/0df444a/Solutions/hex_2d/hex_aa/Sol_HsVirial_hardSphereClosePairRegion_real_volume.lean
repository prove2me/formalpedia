-- Prove2me | solution 1 for HsVirial.hardSphereClosePairRegion_real_volume
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:59:27.37126+00:00
-- url     : https://prove2.me/submissions/874d884c-db73-445e-aeb7-65ef99582d2f

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Theorems.hex_e0.hex_0c.Thm_HsVirial_testClosePairRegion_real_volume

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
        hardSphereClosePairRegion =
      5 * Real.pi ^ 2 / 6 := by
  exact testClosePairRegion_real_volume
end HsVirial
