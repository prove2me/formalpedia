-- Prove2me | solution 1 for Polynomial.eval_comp_X_sub_C
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:51:54.476661+00:00
-- url     : https://prove2.me/submissions/de644a58-b7c0-4d7d-9a65-ed88fbd57722

import Mathlib
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics

set_option autoImplicit true
open Polynomial
open Filter
variable {R : Type*} [CommRing R]
namespace Polynomial
theorem _root_.solution (p : R[X]) (e x : R) : (p.comp (X - C e)).eval x = p.eval (x - e) := by
  rw [eval_comp, eval_sub, eval_X, eval_C]
end Polynomial
