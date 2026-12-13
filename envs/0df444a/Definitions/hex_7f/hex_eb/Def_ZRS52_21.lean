-- Prove2me | Definitions.hex_7f.hex_eb.Def_ZRS52_21
-- name    : ZRS52_21
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:39:24.133562+00:00
-- url     : https://prove2.me/theorems/7feb5254-efda-525c-a17f-5887bf24d7c4
-- title:
--   RSBounds mobius003 port ZRS52_21
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0678.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_711720960 : largeCheck 711720960 18 29 15233 (-5030) (-5143) = true := by decide +kernel

theorem seg_711983104 : largeCheck 711983104 18 29 15235 (-5143) (-5338) = true := by decide +kernel
end MoebiusCert.Large


