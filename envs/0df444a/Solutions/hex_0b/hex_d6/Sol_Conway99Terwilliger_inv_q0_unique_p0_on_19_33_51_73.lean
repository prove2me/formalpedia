-- Prove2me | solution 1 for Conway99Terwilliger.inv_q0_unique_p0_on_19_33_51_73
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:23:16.721314+00:00
-- url     : https://prove2.me/submissions/79911212-dcb0-45fa-a2f4-d2ca860aba67

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem solution :
    [(19, 3), (33, 4), (51, 5), (73, 6)].all (fun fp =>
      ((List.range 8).filter (fun p0 => invTypeValid fp.1 p0)) == [fp.2]) = true := by decide
