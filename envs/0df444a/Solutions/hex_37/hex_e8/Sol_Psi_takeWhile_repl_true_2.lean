-- Prove2me | solution 2 for Psi.takeWhile_repl_true
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:07:40.248516+00:00
-- url     : https://prove2.me/submissions/2875172e-e595-49fd-8dd1-3a3196890e00

import Definitions.hex_4b.hex_13.Def_RequestProject_Psi_RiseComp
import Definitions.hex_fd.hex_f5.Def_RequestProject_Psi_Forward
set_option autoImplicit true
open Psi
theorem solution (m : ℕ) (X : List Bool) :
    (List.replicate m true ++ X).takeWhile id = List.replicate m true ++ X.takeWhile id := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
