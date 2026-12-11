-- Prove2me | solution 1 for HeisenbergSU3Chasms.ppt_complex_partial_transpose_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:07:15.036708+00:00
-- url     : https://prove2.me/submissions/9f27ec59-fc2e-4ce4-99a2-0441e6883131

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

open HeisenbergSU3Chasms

theorem sumN_eq_range (n : Nat) (f : Nat → Rat) :
    sumN n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumN]
  | succ k ih => simp [sumN, ih, Finset.sum_range_succ]

theorem solution (M D : Nat)
    (Q : Nat → Nat → Nat → Nat → QComplex) (x psi : Nat → QComplex) :
    let termTB (i j a b : Nat) : Rat :=
      (qcMul (qcConj (qcMul (x i) (psi a))) (qcMul (Q i b j a) (qcMul (x j) (psi b)))).re
    let termConj (i j a b : Nat) : Rat :=
      (qcMul (qcConj (qcMul (x i) (qcConj (psi a)))) (qcMul (Q i a j b) (qcMul (x j) (qcConj (psi b))))).re
    sumN M (fun i => sumN M (fun j => sumN D (fun a => sumN D (fun b => termTB i j a b)))) =
    sumN M (fun i => sumN M (fun j => sumN D (fun a => sumN D (fun b => termConj i j a b)))) := by
  intro termTB termConj
  simp only [sumN_eq_range]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [termTB, termConj, qcMul, qcConj]
  ring
