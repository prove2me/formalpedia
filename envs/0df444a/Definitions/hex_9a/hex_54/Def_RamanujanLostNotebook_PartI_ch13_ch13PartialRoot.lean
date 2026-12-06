-- Prove2me | Definitions.hex_9a.hex_54.Def_RamanujanLostNotebook_PartI_ch13_ch13PartialRoot
-- name    : RamanujanLostNotebook_PartI_ch13_ch13PartialRoot
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:25:47.357291+00:00
-- url     : https://prove2.me/theorems/9a54f3f3-7dc7-49b1-a7d8-55941bdffc07
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 13: ch13PartialRoot
-- statement:
--   The i-th real zero of the partial theta, selected in the 13.9.3 interval.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13.

import Mathlib
import Definitions.hex_cf.hex_9d.Def_RamanujanLostNotebook_PartI_ch13_ch13PHi
import Definitions.hex_bb.hex_c9.Def_RamanujanLostNotebook_PartI_ch13_ch13PLo
import Definitions.hex_65.hex_dc.Def_RamanujanLostNotebook_PartI_ch13_ch13Partial
import Definitions.hex_b8.hex_db.Def_RamanujanLostNotebook_PartI_ch13_ch13RootIn

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The i-th real zero of the partial theta, selected in the 13.9.3 interval. -/
def ch13PartialRoot (q : ℝ) (i : ℕ) : ℝ :=
  ch13RootIn (ch13Partial (q : ℂ)) (ch13PLo q i) (ch13PHi q i)

end RamanujanLostNotebook.PartI

end


