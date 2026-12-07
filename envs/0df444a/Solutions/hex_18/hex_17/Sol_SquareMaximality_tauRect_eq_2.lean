-- Prove2me | solution 2 for SquareMaximality.tauRect_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:44:59.135571+00:00
-- url     : https://prove2.me/submissions/6a971b89-081c-44eb-b478-92d064f502ce

import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
import Definitions.hex_9e.hex_d0.Def_SquareMaximality_Graph
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
theorem solution (r s : ℕ) :
    tauRect r s = tau (rectangle 0 0 r s) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
