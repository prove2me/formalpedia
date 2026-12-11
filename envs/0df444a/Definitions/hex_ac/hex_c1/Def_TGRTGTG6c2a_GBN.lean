-- Prove2me | Definitions.hex_ac.hex_c1.Def_TGRTGTG6c2a_GBN
-- name    : TGRTGTG6c2a_GBN
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T06:37:42.465781+00:00
-- url     : https://prove2.me/theorems/acc12fe2-2b84-5503-9dc4-525589d469c4
-- title:
--   Type I port chunk 6c2a_GBN
-- statement:
--   Account-local replica of TG6c2a_GBN (imports repointed to TGRTG chain).

import Definitions.hex_d8.hex_11.Def_TGRTG6c1_GridB
import Mathlib
open MeasureTheory
open scoped BigOperators Classical

namespace TernaryGoldbach.MinorArcs
theorem gbn_l0 : chk 18 (-1) (-1) (((-1) + (((-1) + (1)) / 2)) / 2) (0) (2/25) = true := by decide +kernel
theorem gbn_l1 : chk 18 (-1) (((-1) + (((-1) + (1)) / 2)) / 2) (((-1) + (1)) / 2) (0) (2/25) = true := by decide +kernel
theorem gbn_n2 : chk 19 (-1) (-1) (((-1) + (1)) / 2) (0) (2/25) = true :=
  chk_split_m (by decide +kernel) gbn_l0 gbn_l1
theorem gbn_l3 : chk 17 (-1) (((-1) + (1)) / 2) (((((-1) + (1)) / 2) + (((((-1) + (1)) / 2) + (1)) / 2)) / 2) (0) (2/25) = true := by decide +kernel

end TernaryGoldbach.MinorArcs


