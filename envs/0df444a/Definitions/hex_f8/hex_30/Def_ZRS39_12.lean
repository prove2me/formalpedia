-- Prove2me | Definitions.hex_f8.hex_30.Def_ZRS39_12
-- name    : ZRS39_12
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:29:02.27824+00:00
-- url     : https://prove2.me/theorems/f830ecdc-d871-56f7-8d12-ed9f9ce7e221
-- title:
--   RSBounds mobius003 port ZRS39_12
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0510.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_535035904 : largeCheck 535035904 18 28 13207 6613 6285 = true := by decide +kernel

theorem seg_535298048 : largeCheck 535298048 18 28 13210 6285 5355 = true := by decide +kernel

theorem seg_535560192 : largeCheck 535560192 18 28 13214 5355 5769 = true := by decide +kernel
end MoebiusCert.Large


