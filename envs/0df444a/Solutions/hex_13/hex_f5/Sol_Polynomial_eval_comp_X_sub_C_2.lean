-- Prove2me | solution 2 for Polynomial.eval_comp_X_sub_C
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:33:03.958664+00:00
-- url     : https://prove2.me/submissions/124a3d90-3884-4236-8434-7e3fa34f6f4c

import Mathlib
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
set_option autoImplicit true
open Polynomial
open Filter
variable {R : Type*} [CommRing R]
theorem solution (p : R[X]) (e x : R) : (p.comp (X - C e)).eval x = p.eval (x - e) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
