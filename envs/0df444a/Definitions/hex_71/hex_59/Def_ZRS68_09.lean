-- Prove2me | Definitions.hex_71.hex_59.Def_ZRS68_09
-- name    : ZRS68_09
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:52:39.112191+00:00
-- url     : https://prove2.me/theorems/7159a1f8-c9f9-510c-9c4d-5f57b3eefdc7
-- title:
--   RSBounds mobius003 port ZRS68_09
-- statement:
--   Mechanical port of 1 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f :: https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/MoebiusCert/Large/L0867.lean

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
set_option maxRecDepth 100000
set_option Elab.async false
namespace MoebiusCert.Large
theorem seg_909639680 : largeCheck 909639680 18 29 17221 6997 6535 = true := by decide +kernel

theorem seg_909901824 : largeCheck 909901824 18 29 17223 6535 5941 = true := by decide +kernel

theorem seg_910163968 : largeCheck 910163968 18 29 17226 5941 6360 = true := by decide +kernel
end MoebiusCert.Large


