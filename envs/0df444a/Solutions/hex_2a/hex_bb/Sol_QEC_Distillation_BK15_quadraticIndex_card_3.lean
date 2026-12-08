-- Prove2me | solution 3 for QEC.Distillation.BK15.quadraticIndex_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:14:34.744539+00:00
-- url     : https://prove2.me/submissions/2f65b597-f050-42be-8694-cbfa61efaf9c

import Definitions.hex_66.hex_c4.Def_QEC_Coding_Core_Definitions
import Definitions.hex_21.hex_6d.Def_QEC_Distillation_FifteenQubitH_Code
set_option autoImplicit false
open QEC QEC.Distillation QEC.Distillation.BK15
open QEC Coding
theorem solution : Fintype.card QuadraticIndex = 6 := by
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
  | (try unfold Fintype.card; try unfold QuadraticIndex; first | rfl | omega | ring | norm_num | simp_all | grind)
