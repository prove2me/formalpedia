-- Prove2me | Definitions.hex_dc.hex_4b.Def_RamanujanLostNotebook_PartI_ch02_ch02R
-- name    : RamanujanLostNotebook_PartI_ch02_ch02R
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:29:08.82101+00:00
-- url     : https://prove2.me/theorems/dc4b920f-be10-4068-808d-44fe4a7f2b5f
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 2: ch02R
-- statement:
--   R(q) with a specified compatible fifth root r, r^5=q: r H(q)/G(q). The continued-fraction/series bridge is the recalled Chapter 1 identity, not an assumed theorem. Used only with |q|<1; q=0 is excluded from reciprocal formulas.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2.

import Mathlib
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- R(q) with a specified compatible fifth root r, r^5=q: r H(q)/G(q). The continued-fraction/series bridge is the recalled Chapter 1 identity, not an assumed theorem. Used only with |q|<1; q=0 is excluded from reciprocal formulas. -/
noncomputable def ch02R (q r : ℂ) : ℂ := r * rrH q / rrG q

end RamanujanLostNotebook.PartI

end


