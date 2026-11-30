-- Prove2me | solution 1 for Nikodym.rpow_gap_construction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:07:25.986293+00:00
-- url     : https://prove2.me/submissions/665f3b67-d3e6-4e07-9a10-df2bfc0b67d9

import Mathlib
import Definitions.hex_ed.hex_ab.Def_Nikodym_Construction_Arith
import Theorems.hex_22.hex_f7.Thm_Nikodym_rpow_gap

set_option autoImplicit true
open Nikodym
open Real
namespace Nikodym
theorem _root_.solution {q c ε : ℝ} {h n : ℕ} (hq : 1 ≤ q)
    (hs : (3 * h : ℝ) / n ≤ ε / 2) (hc : q ^ (-(ε / 2)) ≤ c) :
    c * q ^ ((h : ℝ) - 2 ^ (1 - (h : ℝ)) - (3 * h : ℝ) / n) ≥
      q ^ ((h : ℝ) - 2 ^ (1 - (h : ℝ)) - ε) :=
  (rpow_gap hq hs hc).ge
end Nikodym
