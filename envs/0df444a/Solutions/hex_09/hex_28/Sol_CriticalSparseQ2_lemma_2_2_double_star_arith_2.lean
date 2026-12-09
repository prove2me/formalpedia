-- Prove2me | solution 2 for CriticalSparseQ2.lemma_2_2_double_star_arith
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:06:06.971567+00:00
-- url     : https://prove2.me/submissions/236482b4-50b5-4745-897b-1dd98d969c33

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR

open CriticalSparseQ2

theorem solution (n c_union c_both e_out : Nat)
    (hn : 4 ≤ n)
    (hunion : n - 3 ≤ c_union)
    (hcount : 1 + c_union + c_both + e_out ≤ n - 2) :
    c_union = n - 3 ∧ c_both = 0 ∧ e_out = 0 :=
  ⟨by omega, by omega, by omega⟩
