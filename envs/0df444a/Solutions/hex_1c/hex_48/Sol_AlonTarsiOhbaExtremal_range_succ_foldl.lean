-- Prove2me | solution 1 for AlonTarsiOhbaExtremal.range_succ_foldl
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:50:23.439676+00:00
-- url     : https://prove2.me/submissions/81af6cb8-4dce-40b5-948f-31d8172371cf

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem solution (n : Nat) (f : Nat → Int) :
    (List.range (n + 1)).foldl (fun acc x => acc + f x) 0
      = (List.range n).foldl (fun acc x => acc + f x) 0 + f n := by
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
