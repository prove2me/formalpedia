-- Prove2me | Definitions.hex_1e.hex_39.Def_ZRS54_18
-- name    : ZRS54_18
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:41:24.585471+00:00
-- url     : https://prove2.me/theorems/1e3933cc-3ac5-5f24-8119-e26b17fec364
-- title:
--   RSBounds mobius003 port ZRS54_18
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0701.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_736100352 : largeCheck 736100352 18 29 15491 1051 1198 = true := by decide +kernel
end MoebiusCert.Large


