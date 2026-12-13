-- Prove2me | Definitions.hex_37.hex_03.Def_ZRS62_02
-- name    : ZRS62_02
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:45:25.016746+00:00
-- url     : https://prove2.me/theorems/37031102-778a-5066-8133-c073d6e063dd
-- title:
--   RSBounds mobius003 port ZRS62_02
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0785.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_823394304 : largeCheck 823394304 18 29 16384 (-460) (-877) = true := by decide +kernel

theorem seg_823656448 : largeCheck 823656448 18 29 16387 (-877) (-482) = true := by decide +kernel

theorem seg_823918592 : largeCheck 823918592 18 29 16389 (-482) (-434) = true := by decide +kernel
end MoebiusCert.Large


