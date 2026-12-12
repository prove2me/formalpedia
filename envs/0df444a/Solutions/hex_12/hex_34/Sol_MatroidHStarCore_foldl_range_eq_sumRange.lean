-- Prove2me | solution 1 for MatroidHStarCore.foldl_range_eq_sumRange
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:32:15.583027+00:00
-- url     : https://prove2.me/submissions/5595f019-8922-49a5-8b6a-49c9203dbaff

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem solution (n : Nat) (f : Nat → Int) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = sumRange n f := by
  have key : ∀ n (a : Int), (List.range n).foldl (fun acc i => acc + f i) a = a + sumRange n f := by
    intro n
    induction n with
    | zero => intro a; simp [sumRange]
    | succ k ih =>
      intro a
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, ih, sumRange]
      omega
  simpa using key n 0
