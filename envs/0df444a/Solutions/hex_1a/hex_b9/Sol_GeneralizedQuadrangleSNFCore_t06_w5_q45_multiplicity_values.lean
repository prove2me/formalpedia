-- Prove2me | solution 1 for GeneralizedQuadrangleSNFCore.t06_w5_q45_multiplicity_values
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:46:52.204905+00:00
-- url     : https://prove2.me/submissions/8bd5060c-c003-44db-9f93-96c5df8a2251

import Definitions.hex_d1.hex_9b.Def_GeneralizedQuadrangleSNFCore_98YA0X

open GeneralizedQuadrangleSNFCore

theorem solution :
    (5 + 5) + 5 * 5 * 6 * 6 + 25 * 26 = 10 * 156 ∧
    10 * 90 = 900 ∧ 10 * 65 = 650 := by decide
