-- Prove2me | Definitions.hex_6c.hex_00.Def_V2T50_psi_125
-- name    : V2T50_psi_125
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T06:42:08.123245+00:00
-- url     : https://prove2.me/theorems/6c00b122-5f7d-59d2-8444-50ebfae57ece
-- title:
--   V2T50_psi_125
-- statement:
--   Kernel-checked sieve chunks 125..127 of `θ` (bit-mask prime sieve, `decide +kernel`).

import Mathlib
import Definitions.hex_e0.hex_71.Def_V2T47_PsiSieve

namespace TernaryGoldbach.Prelim.SieveTab

set_option maxRecDepth 100000 in

def gs125 : List (ℕ × ℕ × ℕ) := [(24499, 17708921934, 17708921939), (24322, 0, 0), (24677, 0, 0), (24306, 0, 0), (24165, 0, 0), (23953, 0, 0), (24716, 0, 0), (25283, 0, 0), (25213, 0, 0), (25125, 0, 0), (24949, 0, 0), (24878, 0, 0), (24950, 0, 0), (25093, 0, 0), (25837, 0, 0), (25785, 0, 0), (25733, 0, 0)]



set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

theorem chunk125 : resEqT (outerT 5 1 3 1 49053526 49043005984922929 49045769906327734 17708420608 17708424649 gs125)

    49477010 49467538594662202 49470314688838056 17717016618 17717020735 = true := by

  decide +kernel

set_option maxRecDepth 100000 in

def gs126 : List (ℕ × ℕ × ℕ) := [(25698, 17717537931, 17717537936), (26390, 0, 0), (26621, 0, 0), (26250, 0, 0), (26163, 0, 0), (25914, 0, 0), (26202, 0, 0), (26434, 0, 0), (26810, 0, 0), (26789, 0, 0), (26489, 0, 0), (26430, 0, 0), (26502, 0, 0), (26594, 0, 0), (26506, 0, 0), (25688, 0, 0)]



set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

theorem chunk126 : resEqT (outerT 5 1 3 1 49477010 49467538594662202 49470314688838056 17717016618 17717020735 gs126)

    49898490 49891194464103516 49893983284033163 17725499179 17725503425 = true := by

  decide +kernel

set_option maxRecDepth 100000 in

def gs127 : List (ℕ × ℕ × ℕ) := [(26128, 17726024783, 17726024788), (26262, 0, 0), (26082, 0, 0), (23038, 0, 0)]



set_option maxRecDepth 100000 in

set_option maxRecDepth 100000 in

theorem chunk127 : resEqT (outerT 5 1 3 1 49898490 49891194464103516 49893983284033163 17725499179 17725503425 gs127)

    50000000 49992322814461771 49995114545621800 17727533179 17727533948 = true := by

  decide +kernel

end TernaryGoldbach.Prelim.SieveTab


