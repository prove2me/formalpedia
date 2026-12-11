-- Prove2me | Definitions.hex_e6.hex_8c.Def_TGRZ_TG6c2a_GBN
-- name    : TGRZ_TG6c2a_GBN
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T06:47:56.670803+00:00
-- url     : https://prove2.me/theorems/e68c43a0-ed0f-58bc-aef2-66b3751264b3
-- title:
--   Type I port chunk 6c2a_GBN
-- statement:
--   Account-local replica of TG6c2a_GBN on the TGRZ chain (bottom anchored at Def_TGRTG6c1_GridB).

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


