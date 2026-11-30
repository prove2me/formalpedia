-- Prove2me | solution 1 for Sqrt6KissingBound.measurableSet_standardBody3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T06:21:24.208577+00:00
-- url     : https://prove2.me/submissions/259fe103-2e28-4217-aa4c-f26741d90a09

import Definitions.hex_fd.hex_2f.Def_Sqrt6KissingBound_CenteredBody
import Definitions.hex_35.hex_b7.Def_Sqrt6KissingBound_BallVolumes
import Definitions.hex_a1.hex_3d.Def_Sqrt6KissingBound_DimensionThree
import Theorems.hex_75.hex_60.Thm_Sqrt6KissingBound_measurableSet_upperBody3
import Theorems.hex_2a.hex_c2.Thm_Sqrt6KissingBound_measurableSet_lowerBicone


set_option autoImplicit true
open Sqrt6KissingBound
noncomputable section
open Set Metric MeasureTheory intervalIntegral
open scoped Interval Real
namespace Sqrt6KissingBound
theorem _root_.solution : MeasurableSet standardBody3 :=
  (measurableSet_lowerBicone 1).union measurableSet_upperBody3
end Sqrt6KissingBound
