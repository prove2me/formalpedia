-- Prove2me | Definitions.hex_ef.hex_f0.Def_ZRS62_12
-- name    : ZRS62_12
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:45:56.184148+00:00
-- url     : https://prove2.me/theorems/eff01c38-2365-5ace-a542-2ee2f3e14dfa
-- title:
--   RSBounds mobius003 port ZRS62_12
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0791.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_829685760 : largeCheck 829685760 18 29 16447 (-990) (-1098) = true := by decide +kernel

theorem seg_829947904 : largeCheck 829947904 18 29 16449 (-1098) (-690) = true := by decide +kernel

theorem seg_830210048 : largeCheck 830210048 18 29 16452 (-690) (-651) = true := by decide +kernel
end MoebiusCert.Large


