-- Prove2me | solution 2 for ExteriorOperatorJensen.q3_quantum_lih_wang_monotonicity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:08:30.503205+00:00
-- url     : https://prove2.me/submissions/bd146f4d-66cc-4c3e-b666-6943cdba6d16

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem solution (tr2 tr3 M : Int)
    (hfloor : 0 ≤ M * tr2 + 2 * tr3) :
    0 ≤ 3 * (M * tr2) + 6 * tr3 := by
  omega
