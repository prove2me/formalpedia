-- Prove2me | solution 3 for QEC.Locality.emptyEdgeActive_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:47.641766+00:00
-- url     : https://prove2.me/submissions/2654a5ff-c840-4ce5-afc4-890ddf842503

import Definitions.hex_33.hex_99.Def_QEC_Locality_CorrectablePartition_EdgeDivision
import Definitions.hex_33.hex_fb.Def_QEC_Locality_SeparatorProfile_EdgeDivision
set_option autoImplicit false
open QEC QEC.Locality
universe u w
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
theorem solution : emptyEdgeActive.card = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
