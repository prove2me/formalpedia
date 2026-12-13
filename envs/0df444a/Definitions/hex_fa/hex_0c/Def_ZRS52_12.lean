-- Prove2me | Definitions.hex_fa.hex_0c.Def_ZRS52_12
-- name    : ZRS52_12
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:37:04.197144+00:00
-- url     : https://prove2.me/theorems/fa0c7b4e-4644-51b5-bc88-0ce2d39ddf21
-- title:
--   RSBounds mobius003 port ZRS52_12
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0673.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_705953792 : largeCheck 705953792 18 29 15171 (-6275) (-6152) = true := by decide +kernel

theorem seg_706215936 : largeCheck 706215936 18 29 15174 (-6152) (-6053) = true := by decide +kernel

theorem seg_706478080 : largeCheck 706478080 18 29 15176 (-6053) (-5818) = true := by decide +kernel
end MoebiusCert.Large


