-- Prove2me | Definitions.hex_83.hex_08.Def_ZRS33_14
-- name    : ZRS33_14
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:25:01.449017+00:00
-- url     : https://prove2.me/theorems/8308d4a1-ef8c-5eb2-9906-fa154f0a733d
-- title:
--   RSBounds mobius003 port ZRS33_14
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0437.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_458752000 : largeCheck 458752000 18 28 12229 (-6388) (-6159) = true := by decide +kernel

theorem seg_459014144 : largeCheck 459014144 18 28 12233 (-6159) (-6074) = true := by decide +kernel

theorem seg_459276288 : largeCheck 459276288 18 28 12236 (-6074) (-5599) = true := by decide +kernel
end MoebiusCert.Large


