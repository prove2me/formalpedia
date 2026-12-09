-- Prove2me | solution 1 for MatrixFormsSNFCore.t14_bil23_srg_64_lap_split
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:27:54.336189+00:00
-- url     : https://prove2.me/submissions/581b5678-6396-4301-947d-422488c9c24b

import Definitions.hex_d2.hex_6c.Def_MatrixFormsSNFCore_9SD89A

open MatrixFormsSNFCore

theorem solution :
    14 + 6 + 1 + 21 + 3 + 6 + 12 + 1 = 64 ∧ 14 + 7 + 1 + 21 + 7 + 13 + 1 = 64 := by decide
