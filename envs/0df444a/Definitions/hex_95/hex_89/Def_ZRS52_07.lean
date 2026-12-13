-- Prove2me | Definitions.hex_95.hex_89.Def_ZRS52_07
-- name    : ZRS52_07
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:36:36.444324+00:00
-- url     : https://prove2.me/theorems/9589ef85-79e5-56fd-b5b7-825c9b84df4f
-- title:
--   RSBounds mobius003 port ZRS52_07
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0670.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_702808064 : largeCheck 702808064 18 29 15137 (-6970) (-6444) = true := by decide +kernel

theorem seg_703070208 : largeCheck 703070208 18 29 15140 (-6444) (-6635) = true := by decide +kernel

theorem seg_703332352 : largeCheck 703332352 18 29 15143 (-6635) (-6531) = true := by decide +kernel
end MoebiusCert.Large


