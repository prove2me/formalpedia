-- Prove2me | Definitions.hex_99.hex_d7.Def_ZRS52_14
-- name    : ZRS52_14
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:37:06.322282+00:00
-- url     : https://prove2.me/theorems/99d752f5-ad6e-56ba-abb1-bf0c4673d83a
-- title:
--   RSBounds mobius003 port ZRS52_14
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0674.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_707264512 : largeCheck 707264512 18 29 15185 (-6361) (-6480) = true := by decide +kernel

theorem seg_707526656 : largeCheck 707526656 18 29 15188 (-6480) (-6159) = true := by decide +kernel

theorem seg_707788800 : largeCheck 707788800 18 29 15191 (-6159) (-6484) = true := by decide +kernel
end MoebiusCert.Large


