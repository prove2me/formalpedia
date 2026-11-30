-- Prove2me | solution 1 for Sqrt6KissingBound.measurableSet_lowerBicone
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T06:07:25.166824+00:00
-- url     : https://prove2.me/submissions/b33d2dc7-cf97-4906-a1c1-31bdeda72534

import Definitions.hex_c2.hex_4c.Def_Sqrt6KissingBound_BodyVolumeAdditivity
import Definitions.hex_ed.hex_72.Def_Sqrt6KissingBound_BiconeGeometry
import Definitions.hex_73.hex_63.Def_Sqrt6KissingBound_LinearProfileIntegral
import Definitions.hex_78.hex_bc.Def_Sqrt6KissingBound_ProfileIntegralReal
import Definitions.hex_94.hex_29.Def_Sqrt6KissingBound_BiconeVolume
import Theorems.hex_38.hex_8c.Thm_Sqrt6KissingBound_measurableSet_rotationalProfile


set_option autoImplicit true
open Sqrt6KissingBound
noncomputable section
open Set Metric MeasureTheory intervalIntegral
open scoped Interval Real
namespace Sqrt6KissingBound
theorem _root_.solution (k : ℕ) : MeasurableSet (lowerBicone k) := by
  exact measurableSet_rotationalProfile (k + 1) measurableSet_Ioo
    (continuous_id.div_const _).measurable
end Sqrt6KissingBound
