-- Prove2me | solution 2 for AaronsonAmbainis.Bridge.hasDegreeLE_iff_hasDegLE
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:55:10.32646+00:00
-- url     : https://prove2.me/submissions/fc78d1ff-0587-4027-9936-011fa7b15531

import Definitions.hex_45.hex_d7.Def_AaronsonAmbainis_Bridge_Basic
import Definitions.hex_00.hex_ba.Def_AaronsonAmbainis_Bridge_ZeroOne
set_option autoImplicit true
open AaronsonAmbainis AaronsonAmbainis.Bridge
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι]
theorem solution {f : Cube ι → ℝ} {d : ℕ} :
    HasDegreeLE f d ↔ HasDegLE (fun b => if b then (-1 : ℝ) else 1) f d := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
