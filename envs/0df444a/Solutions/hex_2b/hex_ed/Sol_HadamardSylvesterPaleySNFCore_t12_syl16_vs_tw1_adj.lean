-- Prove2me | solution 1 for HadamardSylvesterPaleySNFCore.t12_syl16_vs_tw1_adj
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:57:55.980751+00:00
-- url     : https://prove2.me/submissions/85298681-297f-4ce2-b4e2-caa1851e696f

import Definitions.hex_9c.hex_1f.Def_HadamardSylvesterPaleySNFCore_9RN8YB

open HadamardSylvesterPaleySNFCore

theorem solution :
    (12 + 12 + 8 + 2 + 30 : Nat) = hadGraphOrder 16 ∧
    (14 + 8 + 10 + 2 + 30 : Nat) = hadGraphOrder 16 := by decide
