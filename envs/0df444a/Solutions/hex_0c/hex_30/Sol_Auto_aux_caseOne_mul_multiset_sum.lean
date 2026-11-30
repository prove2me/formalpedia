-- Prove2me | solution 1 for Auto.aux_caseOne_mul_multiset_sum
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T13:42:35.4363+00:00
-- url     : https://prove2.me/submissions/128a9c1a-13a2-44df-a5b5-e4df1bbead06

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity


set_option autoImplicit false

theorem solution {α : Type*} (a : ℝ) (P : Multiset α)
    (g : α → ℝ) :
    a * (P.map g).sum = (P.map fun q => a * g q).sum := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons q P ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [mul_add, ih]
