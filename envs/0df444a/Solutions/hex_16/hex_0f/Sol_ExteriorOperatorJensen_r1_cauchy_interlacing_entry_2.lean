-- Prove2me | solution 2 for ExteriorOperatorJensen.r1_cauchy_interlacing_entry
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:07:16.647943+00:00
-- url     : https://prove2.me/submissions/88eeb8e6-8b47-42f0-b877-ec19aabab1f4

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem solution (ai aj : Int) :
    ai * ai - ai * ai = 0 ∧ ai * aj = aj * ai := by
  exact ⟨by omega, Int.mul_comm ai aj⟩
