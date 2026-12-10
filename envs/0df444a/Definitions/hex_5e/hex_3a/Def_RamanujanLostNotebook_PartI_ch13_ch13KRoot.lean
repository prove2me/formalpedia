-- Prove2me | Definitions.hex_5e.hex_3a.Def_RamanujanLostNotebook_PartI_ch13_ch13KRoot
-- name    : RamanujanLostNotebook_PartI_ch13_ch13KRoot
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:31:19.976378+00:00
-- url     : https://prove2.me/theorems/5e3aac6d-20ab-48bc-9075-a7840a3d2659
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 13: ch13KRoot
-- statement:
--   The i-th K_n zero, indexed from one by the interval from Corollary 13.2.1,
--   with its endpoints in increasing order.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13.

import Mathlib
import Definitions.hex_36.hex_ab.Def_RamanujanLostNotebook_PartI_ch13_ch13K
import Definitions.hex_b8.hex_db.Def_RamanujanLostNotebook_PartI_ch13_ch13RootIn

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The i-th K_n zero, indexed from one by the interval from Corollary 13.2.1,
with its endpoints in increasing order. -/
def ch13KRoot (q : ℝ) (n i : ℕ) : ℝ :=
  ch13RootIn (ch13K (q : ℂ) n)
    (-(q ^ (2 * i + 1))⁻¹) (-(q ^ (2 * i - 1))⁻¹)

end RamanujanLostNotebook.PartI

end


