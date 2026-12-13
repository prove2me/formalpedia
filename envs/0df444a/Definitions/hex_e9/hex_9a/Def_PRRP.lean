-- Prove2me | Definitions.hex_e9.hex_9a.Def_PRRP
-- name    : PRRP
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T04:21:36.959958+00:00
-- url     : https://prove2.me/theorems/e99afff8-4e3c-5a38-8366-d6413e375e35
-- title:
--   RSBounds mobius003 port PRRP
-- statement:
--   Mechanical port of 0 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f ::

import Mathlib
import Definitions.hex_4b.hex_4f.Def_RP00

/-- probe: is Def_RP00 importable -/
theorem PRRP_ok : (2 : ℕ) < 3 := by
  decide


