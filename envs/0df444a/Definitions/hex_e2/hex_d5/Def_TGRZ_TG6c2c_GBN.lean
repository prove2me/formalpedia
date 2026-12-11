-- Prove2me | Definitions.hex_e2.hex_d5.Def_TGRZ_TG6c2c_GBN
-- name    : TGRZ_TG6c2c_GBN
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T06:53:24.217246+00:00
-- url     : https://prove2.me/theorems/e2d5ea14-d9c9-52a3-a5e7-074e545cd417
-- title:
--   Type I port chunk 6c2c_GBN
-- statement:
--   Serial-chain replica step TGRZ_TG6c2c_GBN

import Definitions.hex_0d.hex_db.Def_TGRZ_TG6c2b_GBN
import Mathlib
open MeasureTheory
open scoped BigOperators Classical

namespace TernaryGoldbach.MinorArcs
theorem gbn_l9 : chk 15 (-1) (((((-1) + (1)) / 2) + (1)) / 2) (((((((-1) + (1)) / 2) + (1)) / 2) + (((((((-1) + (1)) / 2) + (1)) / 2) + (1)) / 2)) / 2) (((0) + (2/25)) / 2) (2/25) = true := by decide +kernel
theorem gbn_n10 : chk 16 (-1) (((((-1) + (1)) / 2) + (1)) / 2) (((((((-1) + (1)) / 2) + (1)) / 2) + (((((((-1) + (1)) / 2) + (1)) / 2) + (1)) / 2)) / 2) (0) (2/25) = true :=
  chk_split_w (by decide +kernel) gbn_l8 gbn_l9
theorem gbn_l11 : chk 16 (-1) (((((((-1) + (1)) / 2) + (1)) / 2) + (((((((-1) + (1)) / 2) + (1)) / 2) + (1)) / 2)) / 2) (((((((-1) + (1)) / 2) + (1)) / 2) + (1)) / 2) (0) (2/25) = true := by decide +kernel
theorem gbn_n12 : chk 17 (-1) (((((-1) + (1)) / 2) + (1)) / 2) (((((((-1) + (1)) / 2) + (1)) / 2) + (1)) / 2) (0) (2/25) = true :=
  chk_split_m (by decide +kernel) gbn_n10 gbn_l11
theorem gbn_l13 : chk 17 (-1) (((((((-1) + (1)) / 2) + (1)) / 2) + (1)) / 2) (1) (0) (2/25) = true := by decide +kernel
theorem gbn_n14 : chk 18 (-1) (((((-1) + (1)) / 2) + (1)) / 2) (1) (0) (2/25) = true :=
  chk_split_m (by decide +kernel) gbn_n12 gbn_l13
theorem gbn_n15 : chk 19 (-1) (((-1) + (1)) / 2) (1) (0) (2/25) = true :=
  chk_split_m (by decide +kernel) gbn_n7 gbn_n14
theorem gridB_neg : chk 20 (-1) (-1) (1) (0) (2/25) = true :=
  chk_split_m (by decide +kernel) gbn_n2 gbn_n15

end TernaryGoldbach.MinorArcs


