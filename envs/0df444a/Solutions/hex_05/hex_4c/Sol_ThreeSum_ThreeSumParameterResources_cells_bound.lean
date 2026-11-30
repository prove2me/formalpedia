-- Prove2me | solution 1 for ThreeSum.ThreeSumParameterResources.cells_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T15:34:26.476948+00:00
-- url     : https://prove2.me/submissions/72a95355-8518-4f2e-961f-3f23b56c60a0

import Definitions.hex_32.hex_5b.Def_Submission_ThreeSum_LightParameterInit
import Definitions.hex_b9.hex_15.Def_Submission_ThreeSum_EncodedColorPrimeResources
import Definitions.hex_dd.hex_18.Def_Submission_ThreeSum_ThreeSumParameterResources
import Theorems.hex_1b.hex_58.Thm_ThreeSum_ThreeSumParameterResources_local_envelope_le
import Theorems.hex_e3.hex_af.Thm_ThreeSum_EncodedColorResources_scale_bounds
import Theorems.hex_8e.hex_ca.Thm_ThreeSum_LightLocalCoverInitResources_space_bound
import Theorems.hex_c1.hex_3d.Thm_ThreeSum_LightLocalCoverResources_space_bound
import Definitions.hex_5d.hex_60.Def_WeightedCache3SUM_Alias_5ff3e9fe041ca03d
import Definitions.hex_cb.hex_92.Def_WeightedCache3SUM_Alias_f0a4e431f2aa2c77
set_option autoImplicit false
open ThreeSum ThreeSum.ThreeSumParameterResources
open Light Scales BandScales LocalCoverBounds EncodedColorResources StageBounds
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
namespace ThreeSum.ThreeSumParameterResources
theorem _root_.solution (n : ℕ) : cells n ≤ envelope n :=
  by
  have hh := LocalParameterBounds.space_bound 0 (LightParameterInit.half n)
  have he := (local_envelope_le n).trans (scale_bounds n).2.2.2.1
  have hs := (scale_bounds n).1
  unfold cells LightParameterInit.space envelope
  omega
end ThreeSum.ThreeSumParameterResources
