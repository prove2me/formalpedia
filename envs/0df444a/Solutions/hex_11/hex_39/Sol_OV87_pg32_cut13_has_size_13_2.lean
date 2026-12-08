-- Prove2me | solution 2 for OV87.pg32_cut13_has_size_13
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T05:10:02.594249+00:00
-- url     : https://prove2.me/submissions/be5c3e03-b1bf-4bb7-b9da-4d1c0ef5cb0e

import Definitions.hex_dd.hex_68.Def_OV87

open OV87
theorem solution :
    let orig := ((List.range 15).map (fun i => popcount15 (incMask i))).foldl (· + ·) 0
    let rem  := ((List.range 15).map (fun i => popcount15 (cut13A i))).foldl (· + ·) 0
    orig - rem = 13 := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
