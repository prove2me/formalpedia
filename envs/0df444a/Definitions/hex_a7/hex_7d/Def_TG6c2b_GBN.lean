-- Prove2me | Definitions.hex_a7.hex_7d.Def_TG6c2b_GBN
-- name    : TG6c2b_GBN
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-10T11:15:32.487059+00:00
-- url     : https://prove2.me/theorems/a77df23c-9b81-54fd-881e-267050c4f560
-- title:
--   Type I port chunk 6c2b_GBN
-- statement:
--   Ported chunk of the calr3/ternary-goldbach type I formalization (Lean 4.35 upstream, ported to 4.33).
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_6e.hex_35.Def_TG6c2a_GBN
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


