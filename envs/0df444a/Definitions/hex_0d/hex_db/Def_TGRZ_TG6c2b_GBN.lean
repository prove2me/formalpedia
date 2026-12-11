-- Prove2me | Definitions.hex_0d.hex_db.Def_TGRZ_TG6c2b_GBN
-- name    : TGRZ_TG6c2b_GBN
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T06:51:19.741501+00:00
-- url     : https://prove2.me/theorems/0ddb7065-dd17-5e58-b4a3-69f7bb83bce9
-- title:
--   Type I port chunk 6c2b_GBN
-- statement:
--   Serial-chain replica step TGRZ_TG6c2b_GBN

import Definitions.hex_e6.hex_8c.Def_TGRZ_TG6c2a_GBN
import Mathlib
open MeasureTheory
open scoped BigOperators Classical

namespace TernaryGoldbach.MinorArcs
theorem gbn_l4 : chk 16 (-1) (((((-1) + (1)) / 2) + (((((-1) + (1)) / 2) + (1)) / 2)) / 2) (((((((-1) + (1)) / 2) + (((((-1) + (1)) / 2) + (1)) / 2)) / 2) + (((((-1) + (1)) / 2) + (1)) / 2)) / 2) (0) (2/25) = true := by decide +kernel
theorem gbn_l5 : chk 16 (-1) (((((((-1) + (1)) / 2) + (((((-1) + (1)) / 2) + (1)) / 2)) / 2) + (((((-1) + (1)) / 2) + (1)) / 2)) / 2) (((((-1) + (1)) / 2) + (1)) / 2) (0) (2/25) = true := by decide +kernel
theorem gbn_n6 : chk 17 (-1) (((((-1) + (1)) / 2) + (((((-1) + (1)) / 2) + (1)) / 2)) / 2) (((((-1) + (1)) / 2) + (1)) / 2) (0) (2/25) = true :=
  chk_split_m (by decide +kernel) gbn_l4 gbn_l5
theorem gbn_n7 : chk 18 (-1) (((-1) + (1)) / 2) (((((-1) + (1)) / 2) + (1)) / 2) (0) (2/25) = true :=
  chk_split_m (by decide +kernel) gbn_l3 gbn_n6
theorem gbn_l8 : chk 15 (-1) (((((-1) + (1)) / 2) + (1)) / 2) (((((((-1) + (1)) / 2) + (1)) / 2) + (((((((-1) + (1)) / 2) + (1)) / 2) + (1)) / 2)) / 2) (0) (((0) + (2/25)) / 2) = true := by decide +kernel

end TernaryGoldbach.MinorArcs


