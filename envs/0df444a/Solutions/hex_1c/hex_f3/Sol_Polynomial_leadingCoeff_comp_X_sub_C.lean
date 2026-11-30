-- Prove2me | solution 1 for Polynomial.leadingCoeff_comp_X_sub_C
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:21:47.473651+00:00
-- url     : https://prove2.me/submissions/72d52905-f7c1-4dee-81b1-fd798e0b4fb9

import Mathlib
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics

set_option autoImplicit true
open Polynomial
open Filter
variable {R : Type*} [CommRing R]
variable [IsDomain R]
namespace Polynomial
theorem _root_.solution (p : R[X]) (e : R) :
    (p.comp (X - C e)).leadingCoeff = p.leadingCoeff := by
  rw [leadingCoeff_comp (by rw [natDegree_X_sub_C]; exact one_ne_zero), leadingCoeff_X_sub_C,
    one_pow, mul_one]
end Polynomial
