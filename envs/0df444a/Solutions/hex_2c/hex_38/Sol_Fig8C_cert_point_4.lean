-- Prove2me | solution 1 for Fig8C.cert_point_4
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T15:23:16.032666+00:00
-- url     : https://prove2.me/submissions/d1e1e41e-86e7-4961-8d6a-8f4473760895

import Definitions.hex_7e.hex_89.Def_Fig8Shooting_Data

open Fig8C

set_option maxRecDepth 100000 in
theorem solution : run hd (fun _ => true) 100 Ph2 = some Ppt2 := by decide +kernel
