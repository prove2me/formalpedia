-- Prove2me | solution 1 for ThresholdTwinSNFCore.seidel_superdiag_unit
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:40:21.688103+00:00
-- url     : https://prove2.me/submissions/ee0b6490-c9b7-491c-9d0c-df52a7ab7a46

import Definitions.hex_bf.hex_9e.Def_ThresholdTwinSNFCore_8KBTMY

open ThresholdTwinSNFCore

theorem solution (e m : Int) :
    e * m - e * (m - 1) = e := by
  have h1 : e * (m - 1) = e * m - e := by
    rw [Int.mul_sub, Int.mul_one]
  omega
