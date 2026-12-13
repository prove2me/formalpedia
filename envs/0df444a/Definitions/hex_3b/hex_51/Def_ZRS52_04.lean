-- Prove2me | Definitions.hex_3b.hex_51.Def_ZRS52_04
-- name    : ZRS52_04
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:36:33.804368+00:00
-- url     : https://prove2.me/theorems/3b517d47-1d52-554e-ac2e-43e852947c31
-- title:
--   RSBounds mobius003 port ZRS52_04
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0668.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_700973056 : largeCheck 700973056 18 29 15117 (-5409) (-5917) = true := by decide +kernel

theorem seg_701235200 : largeCheck 701235200 18 29 15120 (-5917) (-6750) = true := by decide +kernel

theorem seg_701497344 : largeCheck 701497344 18 29 15123 (-6750) (-6838) = true := by decide +kernel
end MoebiusCert.Large


