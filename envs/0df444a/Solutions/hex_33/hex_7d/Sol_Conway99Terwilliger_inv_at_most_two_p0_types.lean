-- Prove2me | solution 1 for Conway99Terwilliger.inv_at_most_two_p0_types
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:23:00.004978+00:00
-- url     : https://prove2.me/submissions/76de2214-0c37-4a94-b32b-52ab9005ae5f

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem solution :
    (List.range 50).all (fun k =>
      let f := 2 * k + 1
      ((List.range 8).filter (fun p0 => invTypeValid f p0)).length ≤ 2) = true := by decide
