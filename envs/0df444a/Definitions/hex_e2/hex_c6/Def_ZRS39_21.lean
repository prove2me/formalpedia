-- Prove2me | Definitions.hex_e2.hex_c6.Def_ZRS39_21
-- name    : ZRS39_21
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:29:31.108278+00:00
-- url     : https://prove2.me/theorems/e2c64a26-8bd7-5622-ab41-f7f555ab188d
-- title:
--   RSBounds mobius003 port ZRS39_21
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0515.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_540803072 : largeCheck 540803072 18 29 13278 6360 6554 = true := by decide +kernel

theorem seg_541065216 : largeCheck 541065216 18 29 13281 6554 7040 = true := by decide +kernel
end MoebiusCert.Large


