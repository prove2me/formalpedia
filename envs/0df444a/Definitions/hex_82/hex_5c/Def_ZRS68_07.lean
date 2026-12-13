-- Prove2me | Definitions.hex_82.hex_5c.Def_ZRS68_07
-- name    : ZRS68_07
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:52:37.292125+00:00
-- url     : https://prove2.me/theorems/825c36c9-86dd-55b0-a02c-32b7d52f1362
-- title:
--   RSBounds mobius003 port ZRS68_07
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0866.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_908328960 : largeCheck 908328960 18 29 17209 7761 8213 = true := by decide +kernel

theorem seg_908591104 : largeCheck 908591104 18 29 17211 8213 8019 = true := by decide +kernel

theorem seg_908853248 : largeCheck 908853248 18 29 17214 8019 7560 = true := by decide +kernel
end MoebiusCert.Large


