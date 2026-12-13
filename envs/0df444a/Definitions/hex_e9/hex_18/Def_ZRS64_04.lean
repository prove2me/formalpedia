-- Prove2me | Definitions.hex_e9.hex_18.Def_ZRS64_04
-- name    : ZRS64_04
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:48:16.846674+00:00
-- url     : https://prove2.me/theorems/e918d072-425d-5035-8afb-4fed15cd76a7
-- title:
--   RSBounds mobius003 port ZRS64_04
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0812.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_851968000 : largeCheck 851968000 18 29 16666 1178 804 = true := by decide +kernel

theorem seg_852230144 : largeCheck 852230144 18 29 16669 804 993 = true := by decide +kernel

theorem seg_852492288 : largeCheck 852492288 18 29 16671 993 291 = true := by decide +kernel
end MoebiusCert.Large


