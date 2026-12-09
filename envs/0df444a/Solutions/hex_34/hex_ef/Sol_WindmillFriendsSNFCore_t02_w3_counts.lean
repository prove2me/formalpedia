-- Prove2me | solution 1 for WindmillFriendsSNFCore.t02_w3_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:39:34.081971+00:00
-- url     : https://prove2.me/submissions/9b0157fe-ca83-455a-910f-5af75f9f5bfa

import Definitions.hex_1d.hex_5a.Def_WindmillFriendsSNFCore_89KT44

open WindmillFriendsSNFCore

theorem solution :
    windOrder 3 3 = 10 ∧ 3 * 3 * 2 = 18 ∧ 3 * 3 * 4 = 36 ∧
    windOrder 3 5 = 16 ∧ 3 * 5 * 4 = 60 ∧ 3 * 5 * 6 = 90 := by decide
