-- Prove2me | solution 1 for PaleyCyclotomicSNFCore.t11_p81_fracture
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T06:16:52.629981+00:00
-- url     : https://prove2.me/submissions/c4ad275f-9a6b-4c09-8a94-6bc4db2c2bd2

import Definitions.hex_ce.hex_e1.Def_PaleyCyclotomicSNFCore_8QASMT

open PaleyCyclotomicSNFCore

theorem solution : 16 + 24 + 26 + 14 + 1 = 81 ∧ paleyTq 81 = 18 := by decide
