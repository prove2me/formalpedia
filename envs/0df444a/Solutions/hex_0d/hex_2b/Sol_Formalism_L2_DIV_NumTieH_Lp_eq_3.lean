-- Prove2me | solution 3 for Formalism.L2.DIV.NumTieH.Lp_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:48:05.579153+00:00
-- url     : https://prove2.me/submissions/5eac1a4b-0f48-4124-81ba-1aa3b0242986

import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_5f.hex_7c.Def_Formalism_SharpRestriction_Divisibility_HookProducts_HookProd
import Definitions.hex_d6.hex_bf.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeNum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.NumTieH
open Formalism.BasicNotions Formalism.L2.DIV Formalism.MainNotions.G
variable (D : D7) (L : SizeData₂ D) (Del h0 : ℕ)
theorem solution : (ofRecord D L Del h0).Lp = DV.Lprime D L := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ofRecord; try unfold Del; try unfold DV.Lprime; first | rfl | ring | abel | norm_num | simp_all | grind)
