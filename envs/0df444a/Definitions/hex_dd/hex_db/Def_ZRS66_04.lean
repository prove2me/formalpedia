-- Prove2me | Definitions.hex_dd.hex_db.Def_ZRS66_04
-- name    : ZRS66_04
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:49:42.708339+00:00
-- url     : https://prove2.me/theorems/dddb0ab8-36ec-5471-a61b-7a87acfcb583
-- title:
--   RSBounds mobius003 port ZRS66_04
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0838.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_879230976 : largeCheck 879230976 18 29 16931 1539 1129 = true := by decide +kernel

theorem seg_879493120 : largeCheck 879493120 18 29 16933 1129 1392 = true := by decide +kernel

theorem seg_879755264 : largeCheck 879755264 18 29 16936 1392 872 = true := by decide +kernel
end MoebiusCert.Large


