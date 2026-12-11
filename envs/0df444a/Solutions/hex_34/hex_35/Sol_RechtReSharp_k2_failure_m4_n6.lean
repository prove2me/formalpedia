-- Prove2me | solution 1 for RechtReSharp.k2_failure_m4_n6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:45:16.823005+00:00
-- url     : https://prove2.me/submissions/b671e4f4-c758-4d6f-bf9e-f7b38018801b

import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD

open RechtReSharp

theorem solution :
    (6 : Int) * 6 * (2 - 1) < 4 * (6 - 1) * 2 := by omega
