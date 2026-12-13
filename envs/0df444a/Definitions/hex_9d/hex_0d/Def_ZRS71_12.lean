-- Prove2me | Definitions.hex_9d.hex_0d.Def_ZRS71_12
-- name    : ZRS71_12
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:57:07.203207+00:00
-- url     : https://prove2.me/theorems/9d0dc4ea-6c3a-559c-93c5-081eaae2431b
-- title:
--   RSBounds mobius003 port ZRS71_12
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0909.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_953417728 : largeCheck 953417728 18 29 17631 4465 5035 = true := by decide +kernel

theorem seg_953679872 : largeCheck 953679872 18 29 17633 5035 5050 = true := by decide +kernel

theorem seg_953942016 : largeCheck 953942016 18 29 17635 5050 5185 = true := by decide +kernel
end MoebiusCert.Large


