-- Prove2me | solution 2 for AaronsonAmbainis.Bridge.card_points
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:28:45.89014+00:00
-- url     : https://prove2.me/submissions/16a73149-dcf2-4a9e-806d-77fac9d30614

import Definitions.hex_a5.hex_8b.Def_AaronsonAmbainis_Bridge_Capstone
import Definitions.hex_26.hex_88.Def_AaronsonAmbainis_Bridge_Instance
set_option autoImplicit true
open AaronsonAmbainis AaronsonAmbainis.Bridge
open Finset MvPolynomial
theorem solution (N : ℕ) : (Fintype.card (Fin N → Bool) : ℝ) = 2 ^ N := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
