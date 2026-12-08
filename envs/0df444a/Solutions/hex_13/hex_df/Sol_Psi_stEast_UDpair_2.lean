-- Prove2me | solution 2 for Psi.stEast_UDpair
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:30:10.785614+00:00
-- url     : https://prove2.me/submissions/a2755647-2582-4b38-be34-927f59f429de

import Definitions.hex_3c.hex_6f.Def_RequestProject_Psi_Defs
import Definitions.hex_57.hex_ca.Def_RequestProject_Psi_PathLemmas
set_option autoImplicit true
open Psi
theorem solution (x : Bool) : stEast [true, false] x = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
