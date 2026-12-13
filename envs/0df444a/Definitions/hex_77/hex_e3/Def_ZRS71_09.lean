-- Prove2me | Definitions.hex_77.hex_e3.Def_ZRS71_09
-- name    : ZRS71_09
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:56:42.248615+00:00
-- url     : https://prove2.me/theorems/77e355b2-1b29-5b52-ba09-54cf7b447cbe
-- title:
--   RSBounds mobius003 port ZRS71_09
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0907.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_951582720 : largeCheck 951582720 18 29 17614 4899 5201 = true := by decide +kernel

theorem seg_951844864 : largeCheck 951844864 18 29 17616 5201 4942 = true := by decide +kernel

theorem seg_952107008 : largeCheck 952107008 18 29 17618 4942 4600 = true := by decide +kernel
end MoebiusCert.Large


