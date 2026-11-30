-- Prove2me | solution 1 for P2M_Polynomial_coeff_X_sub_C_pow__d0a7a71de5e6
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:33:55.101408+00:00
-- url     : https://prove2.me/submissions/0141c0d2-9bcf-4eda-bf83-709bd2dfa25d

import Mathlib
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics

set_option autoImplicit true
open Polynomial
open Filter
namespace Polynomial
theorem _root_.solution {R : Type*} [CommRing R] (e : R) (i n : ℕ) :
    ((X - C e) ^ i).coeff n = (-e) ^ (i - n) * (i.choose n : R) := by
  rw [sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
end Polynomial
