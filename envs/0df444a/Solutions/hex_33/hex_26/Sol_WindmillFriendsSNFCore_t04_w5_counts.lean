-- Prove2me | solution 1 for WindmillFriendsSNFCore.t04_w5_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:40:07.062542+00:00
-- url     : https://prove2.me/submissions/8791d5b0-2d2e-4614-84cf-25d52b023ceb

import Definitions.hex_1d.hex_5a.Def_WindmillFriendsSNFCore_89KT44

open WindmillFriendsSNFCore

theorem solution :
    windOrder 5 3 = 16 ∧ 5 * 3 * 2 = 30 ∧ 5 * 3 * 4 = 60 ∧
    windOrder 5 5 = 26 ∧ 5 * 5 * 4 = 100 ∧ 5 * 5 * 6 = 150 := by decide
