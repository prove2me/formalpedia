-- Prove2me | Definitions.hex_cb.hex_0e.Def_ZRS39_14
-- name    : ZRS39_14
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:29:26.588652+00:00
-- url     : https://prove2.me/theorems/cb0ea0a6-eccb-5a18-a3c0-7ba8721403ce
-- title:
--   RSBounds mobius003 port ZRS39_14
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0511.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_536346624 : largeCheck 536346624 18 28 13223 5202 5452 = true := by decide +kernel

theorem seg_536608768 : largeCheck 536608768 18 28 13227 5452 6222 = true := by decide +kernel

theorem seg_536870912 : largeCheck 536870912 18 29 13230 6222 6241 = true := by decide +kernel
end MoebiusCert.Large


