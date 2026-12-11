-- Prove2me | Definitions.hex_c2.hex_f2.Def_TG6c2c_GBN
-- name    : TG6c2c_GBN
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-10T13:02:24.266221+00:00
-- url     : https://prove2.me/theorems/c2f2a855-936d-5211-8934-f6f2ec7d7d93
-- title:
--   Type I port chunk 6c2c_GBN
-- statement:
--   Ported chunk of the calr3/ternary-goldbach type I formalization (Lean 4.35 upstream, ported to 4.33).
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_a7.hex_7d.Def_TG6c2b_GBN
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


