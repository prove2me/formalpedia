-- Prove2me | solution 1 for OV87.pg32_cut13_has_size_13
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:31:17.159675+00:00
-- url     : https://prove2.me/submissions/f602b0c1-bb81-402c-b7d9-94a23ecac1f1

import Definitions.hex_dd.hex_68.Def_OV87

open OV87 in
theorem solution :
    let orig := ((List.range 15).map (fun i => popcount15 (incMask i))).foldl (· + ·) 0
    let rem  := ((List.range 15).map (fun i => popcount15 (cut13A i))).foldl (· + ·) 0
    orig - rem = 13 := by
  decide
