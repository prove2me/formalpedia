-- Prove2me | Definitions.hex_a2.hex_e0.Def_RamanujanLostNotebook_PartI_ch02_ch02S1
-- name    : RamanujanLostNotebook_PartI_ch02_ch02S1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:29:04.425205+00:00
-- url     : https://prove2.me/theorems/a2e0cf29-c7a6-4e7d-9972-84d7b178a7fa
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 2: ch02S1
-- statement:
--   s1 from (2.5.1), p.75, on the logarithmic q-cover. Its denominator phi(-q^5) has no zeros for |q|<1 by its product.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2.

import Mathlib
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- s1 from (2.5.1), p.75, on the logarithmic q-cover. Its denominator phi(-q^5) has no zeros for |q|<1 by its product. -/
noncomputable def ch02S1 (z : ℂ) : ℂ := thetaPhi (-Complex.exp z) / thetaPhi (-Complex.exp (5 * z))

end RamanujanLostNotebook.PartI

end


