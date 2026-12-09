-- Prove2me | solution 1 for CriticalSparseQ2.lemma_2_2_double_star_arith
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:31:57.386175+00:00
-- url     : https://prove2.me/submissions/93e05fbc-2daf-42b3-9d14-322fe6dc6351

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

open CriticalSparseQ2

theorem solution (n c_union c_both e_out : Nat)
    (hn : 4 ≤ n)
    (hunion : n - 3 ≤ c_union)
    (hcount : 1 + c_union + c_both + e_out ≤ n - 2) :
    c_union = n - 3 ∧ c_both = 0 ∧ e_out = 0 := by
  omega
