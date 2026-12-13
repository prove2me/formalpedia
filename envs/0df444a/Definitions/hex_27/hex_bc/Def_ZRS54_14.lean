-- Prove2me | Definitions.hex_27.hex_bc.Def_ZRS54_14
-- name    : ZRS54_14
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:41:24.557888+00:00
-- url     : https://prove2.me/theorems/27bca345-93b7-5684-888c-aad5cdee115c
-- title:
--   RSBounds mobius003 port ZRS54_14
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0699.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_733478912 : largeCheck 733478912 18 29 15464 321 494 = true := by decide +kernel

theorem seg_733741056 : largeCheck 733741056 18 29 15467 494 555 = true := by decide +kernel

theorem seg_734003200 : largeCheck 734003200 18 29 15469 555 659 = true := by decide +kernel
end MoebiusCert.Large


