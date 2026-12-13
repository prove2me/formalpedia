-- Prove2me | Definitions.hex_d6.hex_42.Def_ZRS25_09
-- name    : ZRS25_09
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:18:37.961321+00:00
-- url     : https://prove2.me/theorems/d642903f-ef1c-5995-9f8d-aae042a0e68e
-- title:
--   RSBounds mobius003 port ZRS25_09
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0329.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_345505792 : largeCheck 345505792 18 28 10613 1550 1612 = true := by decide +kernel

theorem seg_345767936 : largeCheck 345767936 18 28 10617 1612 1457 = true := by decide +kernel

theorem seg_346030080 : largeCheck 346030080 18 28 10621 1457 1286 = true := by decide +kernel
end MoebiusCert.Large


