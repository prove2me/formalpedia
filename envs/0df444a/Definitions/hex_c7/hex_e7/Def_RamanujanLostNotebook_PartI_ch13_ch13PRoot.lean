-- Prove2me | Definitions.hex_c7.hex_e7.Def_RamanujanLostNotebook_PartI_ch13_ch13PRoot
-- name    : RamanujanLostNotebook_PartI_ch13_ch13PRoot
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:29:01.118741+00:00
-- url     : https://prove2.me/theorems/c7e7c04a-eb48-4473-b429-24a6a96ed433
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 13: ch13PRoot
-- statement:
--   The i-th real zero of p_n, selected in the interval printed in Theorem 13.9.1.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13.

import Mathlib
import Definitions.hex_2d.hex_2d.Def_RamanujanLostNotebook_PartI_ch13_ch13P
import Definitions.hex_cf.hex_9d.Def_RamanujanLostNotebook_PartI_ch13_ch13PHi
import Definitions.hex_bb.hex_c9.Def_RamanujanLostNotebook_PartI_ch13_ch13PLo
import Definitions.hex_b8.hex_db.Def_RamanujanLostNotebook_PartI_ch13_ch13RootIn

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The i-th real zero of p_n, selected in the interval printed in Theorem 13.9.1. -/
def ch13PRoot (q : ℝ) (n i : ℕ) : ℝ :=
  ch13RootIn (ch13P (q : ℂ) n) (ch13PLo q i) (ch13PHi q i)

end RamanujanLostNotebook.PartI

end


