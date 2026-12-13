-- Prove2me | Definitions.hex_60.hex_8b.Def_ZRS64_07
-- name    : ZRS64_07
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:48:19.221771+00:00
-- url     : https://prove2.me/theorems/608b06cc-b5cd-5aee-b26c-0d621dfc6272
-- title:
--   RSBounds mobius003 port ZRS64_07
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0814.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_853803008 : largeCheck 853803008 18 29 16684 (-1126) (-1632) = true := by decide +kernel

theorem seg_854065152 : largeCheck 854065152 18 29 16687 (-1632) (-1690) = true := by decide +kernel

theorem seg_854327296 : largeCheck 854327296 18 29 16689 (-1690) (-2082) = true := by decide +kernel
end MoebiusCert.Large


