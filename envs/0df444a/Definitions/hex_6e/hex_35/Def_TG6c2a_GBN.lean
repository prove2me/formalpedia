-- Prove2me | Definitions.hex_6e.hex_35.Def_TG6c2a_GBN
-- name    : TG6c2a_GBN
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-10T10:31:33.448069+00:00
-- url     : https://prove2.me/theorems/6e351959-54c6-52c0-ad53-29ab07dfc81b
-- title:
--   Type I port chunk 6c2a_GBN
-- statement:
--   Ported chunk of the calr3/ternary-goldbach type I formalization (Lean 4.35 upstream, ported to 4.33).
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_98.hex_77.Def_TG6c1_GridB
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


