-- Prove2me | Definitions.hex_62.hex_c6.Def_ZRS66_09
-- name    : ZRS66_09
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:49:47.529238+00:00
-- url     : https://prove2.me/theorems/62c60819-eb23-597f-8ab5-1e2a0d36c55d
-- title:
--   RSBounds mobius003 port ZRS66_09
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0841.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_882376704 : largeCheck 882376704 18 29 16961 2839 2859 = true := by decide +kernel

theorem seg_882638848 : largeCheck 882638848 18 29 16963 2859 2844 = true := by decide +kernel

theorem seg_882900992 : largeCheck 882900992 18 29 16966 2844 2973 = true := by decide +kernel
end MoebiusCert.Large


