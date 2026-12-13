-- Prove2me | Definitions.hex_44.hex_28.Def_ZRS68_02
-- name    : ZRS68_02
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:52:08.479318+00:00
-- url     : https://prove2.me/theorems/44282322-1a9f-5e9e-8e08-9dd89177f074
-- title:
--   RSBounds mobius003 port ZRS68_02
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0863.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_905183232 : largeCheck 905183232 18 29 17179 9032 8426 = true := by decide +kernel

theorem seg_905445376 : largeCheck 905445376 18 29 17181 8426 8707 = true := by decide +kernel

theorem seg_905707520 : largeCheck 905707520 18 29 17184 8707 9044 = true := by decide +kernel
end MoebiusCert.Large


