-- Prove2me | solution 2 for MatroidHStarCore.foldl_range_eq_sumRange
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:35:33.751468+00:00
-- url     : https://prove2.me/submissions/cc754730-14cc-42c6-b5a3-cbd7249bc5f9

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem solution (n : Nat) (f : Nat → Int) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = sumRange n f := by
  have hgen : ∀ (m : Nat) (init : Int),
      (List.range m).foldl (fun acc i => acc + f i) init = init + sumRange m f := by
    intro m
    induction m with
    | zero => intro init; simp [sumRange]
    | succ m ih =>
      intro init
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      simp [sumRange, Int.add_assoc]
  rw [hgen n 0, Int.zero_add]
