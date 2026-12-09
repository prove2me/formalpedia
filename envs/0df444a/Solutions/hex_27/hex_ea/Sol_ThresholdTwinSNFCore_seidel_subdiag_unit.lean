-- Prove2me | solution 1 for ThresholdTwinSNFCore.seidel_subdiag_unit
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:40:38.30394+00:00
-- url     : https://prove2.me/submissions/49f5f553-8a7b-4c80-890a-b0a7b0bd9cda

import Definitions.hex_bf.hex_9e.Def_ThresholdTwinSNFCore_8KBTMY

open ThresholdTwinSNFCore

theorem solution (m : Int) :
    2 * m - (2 * m - 1) = 1 := by omega
