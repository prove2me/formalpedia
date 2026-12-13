-- Prove2me | Definitions.hex_37.hex_0a.Def_ZRS71_04
-- name    : ZRS71_04
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:55:11.193738+00:00
-- url     : https://prove2.me/theorems/370a56ea-d7a0-5b4d-a027-775a4d5d9ee6
-- title:
--   RSBounds mobius003 port ZRS71_04
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0904.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_948436992 : largeCheck 948436992 18 29 17584 6268 5919 = true := by decide +kernel

theorem seg_948699136 : largeCheck 948699136 18 29 17587 5919 5372 = true := by decide +kernel

theorem seg_948961280 : largeCheck 948961280 18 29 17589 5372 5328 = true := by decide +kernel
end MoebiusCert.Large


