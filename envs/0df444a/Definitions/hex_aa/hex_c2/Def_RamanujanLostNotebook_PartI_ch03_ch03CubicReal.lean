-- Prove2me | Definitions.hex_aa.hex_c2.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicReal
-- name    : RamanujanLostNotebook_PartI_ch03_ch03CubicReal
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:17:47.073236+00:00
-- url     : https://prove2.me/theorems/aac22e21-3168-412d-9366-8e2a2164b181
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 3: ch03CubicReal
-- statement:
--   Real-valued cubic continued fraction, with the signed real cube root.
--   All uses have |q|<1; convergence of its complex convergents is part of the
--   corresponding theorem conclusion. This avoids confusing G(q) with rrG.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3.

import Mathlib
import Definitions.hex_5f.hex_18.Def_RamanujanLostNotebook_PartI_ch03_ch03Cubic
import Definitions.hex_cd.hex_87.Def_RamanujanLostNotebook_PartI_ch03_ch03SignedRoot

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Real-valued cubic continued fraction, with the signed real cube root.
All uses have |q|<1; convergence of its complex convergents is part of the
corresponding theorem conclusion. This avoids confusing G(q) with rrG. -/
noncomputable def ch03CubicReal (q : ℝ) : ℝ :=
  (ch03Cubic (ch03SignedRoot q : ℂ)).re

end RamanujanLostNotebook.PartI

end


