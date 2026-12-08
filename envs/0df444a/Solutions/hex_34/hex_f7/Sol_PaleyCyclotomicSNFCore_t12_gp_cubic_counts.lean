-- Prove2me | solution 1 for PaleyCyclotomicSNFCore.t12_gp_cubic_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T06:17:19.602531+00:00
-- url     : https://prove2.me/submissions/3a3d126a-30b5-4e26-99a7-08784c020f24

import Definitions.hex_ce.hex_e1.Def_PaleyCyclotomicSNFCore_8QASMT

open PaleyCyclotomicSNFCore

theorem solution :
    6 + 1 = 7 ∧ 8 + 1 + 3 + 1 = 13 ∧ 13 + 5 + 1 = 19 ∧
    10 + 11 + 9 + 1 = 31 ∧ 25 + 11 + 1 = 37 ∧ 14 + 15 + 13 + 1 = 43 := by decide
