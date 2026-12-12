-- Prove2me | solution 1 for Fig8C.cert_chunk_2
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T15:23:04.586202+00:00
-- url     : https://prove2.me/submissions/208a498d-e25b-4700-884d-0d427f95fd62

import Definitions.hex_7e.hex_89.Def_Fig8Shooting_Data

open Fig8C

set_option maxRecDepth 100000 in
theorem solution : runS hd h2I chkFar 40 X2 N2 = some (X3, N3) := by decide +kernel
