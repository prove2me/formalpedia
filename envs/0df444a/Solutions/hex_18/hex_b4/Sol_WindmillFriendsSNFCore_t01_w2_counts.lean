-- Prove2me | solution 1 for WindmillFriendsSNFCore.t01_w2_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:39:17.437243+00:00
-- url     : https://prove2.me/submissions/555dc09e-71e3-40dd-9450-67679f181f30

import Definitions.hex_1d.hex_5a.Def_WindmillFriendsSNFCore_89KT44

open WindmillFriendsSNFCore

theorem solution :
    windOrder 2 2 = 5 ∧ 2 * 2 * 1 = 4 ∧ 2 * 2 * 3 = 12 ∧
    windOrder 2 3 = 7 ∧ 2 * 3 * 2 = 12 ∧ 2 * 3 * 4 = 24 := by decide
