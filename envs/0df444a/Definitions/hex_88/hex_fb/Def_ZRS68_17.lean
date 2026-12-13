-- Prove2me | Definitions.hex_88.hex_fb.Def_ZRS68_17
-- name    : ZRS68_17
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:53:08.22932+00:00
-- url     : https://prove2.me/theorems/88fb3115-39ab-503e-b55d-5d3d5f3e3950
-- title:
--   RSBounds mobius003 port ZRS68_17
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0872.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_914620416 : largeCheck 914620416 18 29 17268 5414 5133 = true := by decide +kernel

theorem seg_914882560 : largeCheck 914882560 18 29 17271 5133 5001 = true := by decide +kernel

theorem seg_915144704 : largeCheck 915144704 18 29 17273 5001 5459 = true := by decide +kernel
end MoebiusCert.Large


