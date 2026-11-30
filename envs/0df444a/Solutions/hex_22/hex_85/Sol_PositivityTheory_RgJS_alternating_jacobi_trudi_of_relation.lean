-- Prove2me | solution 1 for PositivityTheory.RgJS.alternating_jacobi_trudi_of_relation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:48:26.517998+00:00
-- url     : https://prove2.me/submissions/df012dcc-2b6a-4fa6-b882-205f59835f30

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_89.hex_fb.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_StaircaseDeterminants_AlternatingJacobiTrudiOfRelation
import Theorems.hex_66.hex_98.Thm_PositivityTheory_RgJS_SkewJacobiTrudiStaircase_factor
import Theorems.hex_90.hex_d7.Thm_PositivityTheory_RgJS_SkewJacobiTrudiStaircase_det_hM_stair
import Theorems.hex_85.hex_66.Thm_PositivityTheory_RgJS_SkewJacobiTrudiStaircase_hM_add_stair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open PositivityTheory PositivityTheory.RgJS
open SkewJacobiTrudiStaircase
namespace PositivityTheory.RgJS
theorem _root_.solution : ERel → AltJT := by
  intro hE m α l
  unfold altN jt
  rw [factor hE α, factor hE α, det_mul, det_mul, det_hM_stair, mul_one, hM_add_stair]
end PositivityTheory.RgJS
