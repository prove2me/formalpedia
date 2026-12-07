-- Prove2me | solution 2 for GroundTheory.GroupCoh.triangle_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:29:26.844652+00:00
-- url     : https://prove2.me/submissions/1129be83-c5f0-4a60-9b22-ff9d29b6919f

import Mathlib
import Definitions.hex_3b.hex_98.Def_GroundTheory_TateCohomology_DimensionShift
import Definitions.hex_77.hex_d0.Def_GroundTheory_TateCohomology_CochainReverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
universe u
open CategoryTheory Limits groupCohomology
open GroundTheory GroundTheory.GroupCoh
theorem solution : triangle 0 = 0 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
