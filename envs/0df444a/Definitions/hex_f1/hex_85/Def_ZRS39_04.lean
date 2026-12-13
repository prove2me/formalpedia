-- Prove2me | Definitions.hex_f1.hex_85.Def_ZRS39_04
-- name    : ZRS39_04
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:28:32.97573+00:00
-- url     : https://prove2.me/theorems/f1852e1f-379d-5f3c-b69a-02d1149091d2
-- title:
--   RSBounds mobius003 port ZRS39_04
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0505.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_530055168 : largeCheck 530055168 18 28 13146 6483 6764 = true := by decide +kernel

theorem seg_530317312 : largeCheck 530317312 18 28 13149 6764 6826 = true := by decide +kernel

theorem seg_530579456 : largeCheck 530579456 18 28 13152 6826 7556 = true := by decide +kernel
end MoebiusCert.Large


