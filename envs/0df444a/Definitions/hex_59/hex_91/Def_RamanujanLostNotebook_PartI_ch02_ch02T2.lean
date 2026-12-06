-- Prove2me | Definitions.hex_59.hex_91.Def_RamanujanLostNotebook_PartI_ch02_ch02T2
-- name    : RamanujanLostNotebook_PartI_ch02_ch02T2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:29:21.367247+00:00
-- url     : https://prove2.me/theorems/599141e1-db9e-4ae3-9553-49d0204635d1
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 2: ch02T2
-- statement:
--   t2 from Theorem 2.5.1, p.77: q^(1/5) chi(-q^(1/5))/chi(-q^5), with all powers given by exp of one z.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2.

import Mathlib
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- t2 from Theorem 2.5.1, p.77: q^(1/5) chi(-q^(1/5))/chi(-q^5), with all powers given by exp of one z. -/
noncomputable def ch02T2 (z : ℂ) : ℂ :=
  Complex.exp (z / 5) * thetaChi (-Complex.exp (z / 5)) / thetaChi (-Complex.exp (5 * z))

end RamanujanLostNotebook.PartI

end


