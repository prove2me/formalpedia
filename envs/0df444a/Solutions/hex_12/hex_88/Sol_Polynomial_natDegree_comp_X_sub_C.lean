-- Prove2me | solution 1 for Polynomial.natDegree_comp_X_sub_C
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:22:06.390754+00:00
-- url     : https://prove2.me/submissions/0687a64d-cb60-43d7-9a5f-c3d0452d9975

import Mathlib
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics

set_option autoImplicit true
open Polynomial
open Filter
variable {R : Type*} [CommRing R]
variable [IsDomain R]
namespace Polynomial
theorem _root_.solution (p : R[X]) (e : R) : (p.comp (X - C e)).natDegree = p.natDegree := by
  rw [natDegree_comp, natDegree_X_sub_C, mul_one]
end Polynomial
