-- Prove2me | Definitions.hex_db.hex_80.Def_ZRS35_02
-- name    : ZRS35_02
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:25:57.279476+00:00
-- url     : https://prove2.me/theorems/db80e46e-0a07-5753-966e-dc8ff3b0254f
-- title:
--   RSBounds mobius003 port ZRS35_02
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0456.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_478412800 : largeCheck 478412800 18 28 12489 (-2863) (-2826) = true := by decide +kernel

theorem seg_478674944 : largeCheck 478674944 18 28 12492 (-2826) (-3730) = true := by decide +kernel

theorem seg_478937088 : largeCheck 478937088 18 28 12496 (-3730) (-3364) = true := by decide +kernel
end MoebiusCert.Large


