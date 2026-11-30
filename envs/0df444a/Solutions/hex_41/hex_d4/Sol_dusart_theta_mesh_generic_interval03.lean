-- Prove2me | solution 1 for dusart_theta_mesh_generic_interval03
-- status  : ACCEPTED   (prove)
-- author  : @abcdefg
-- created : 2026-10-17T04:55:40.674896+00:00
-- url     : https://prove2.me/submissions/9f37cfe6-3ea1-4d13-87e1-c7003b52349c

import Definitions.hex_1d.hex_1a.Def_dusart_theta_mesh_compact_interval03
theorem solution : DusartNumeric.GenericSpec 3220562176 4831174912 3220498643003530 4831110639262732 := DusartCompactIntervals.interval3_generic
