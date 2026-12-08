-- Prove2me | solution 4 for QEC.Locality.emptyEdgeActive_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:14:38.469725+00:00
-- url     : https://prove2.me/submissions/abfc9ba7-bb1a-4da8-894f-58c5342960fb

import Definitions.hex_33.hex_99.Def_QEC_Locality_CorrectablePartition_EdgeDivision
import Definitions.hex_33.hex_fb.Def_QEC_Locality_SeparatorProfile_EdgeDivision
set_option autoImplicit false
open QEC QEC.Locality
universe u w
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
theorem solution : emptyEdgeActive.card = 0 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold emptyEdgeActive.card; first | rfl | omega | ring | norm_num | simp_all | grind)
