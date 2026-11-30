-- Prove2me | solution 1 for Real.gamma_add_nat_div_gamma_eq_ascPochhammer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:09:48.387409+00:00
-- url     : https://prove2.me/submissions/9f3af502-ef78-4587-939b-cbbb94f2e794

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma

set_option autoImplicit true
@[expose] public section
open Finset Polynomial
public section
noncomputable section
open Real
namespace Real
theorem _root_.solution
    (x : ℝ) (hx : 0 < x) (n : ℕ) :
    Gamma (x + n) / Gamma x = (ascPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp [ne_of_gt (Gamma_pos_of_pos hx)]
  | succ n ih =>
      rw [Nat.cast_succ]
      rw [show x + ((n : ℝ) + 1) = (x + n) + 1 by ring]
      rw [Gamma_add_one (by positivity : x + (n : ℝ) ≠ 0)]
      rw [ascPochhammer_succ_eval]
      rw [mul_div_assoc, ih]
      ring
end Real
