-- Prove2me | Definitions.hex_be.hex_1a.Def_ZRS66_14
-- name    : ZRS66_14
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:50:14.796897+00:00
-- url     : https://prove2.me/theorems/be1a99ea-d007-582c-a32d-08c599e4e79e
-- title:
--   RSBounds mobius003 port ZRS66_14
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0844.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_885522432 : largeCheck 885522432 18 29 16991 4233 4383 = true := by decide +kernel

theorem seg_885784576 : largeCheck 885784576 18 29 16994 4383 4466 = true := by decide +kernel

theorem seg_886046720 : largeCheck 886046720 18 29 16996 4466 4542 = true := by decide +kernel
end MoebiusCert.Large


