-- Prove2me | Definitions.hex_df.hex_95.Def_RamanujanLostNotebook_PartI_ch02_ch02S2
-- name    : RamanujanLostNotebook_PartI_ch02_ch02S2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:29:20.040461+00:00
-- url     : https://prove2.me/theorems/df95f459-bba5-44ca-8e0d-66e0b883d053
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 2: ch02S2
-- statement:
--   s2 from Theorem 2.5.1, p.77, with compatible fifth roots q^(1/5)=exp(z/5).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2.

import Mathlib
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- s2 from Theorem 2.5.1, p.77, with compatible fifth roots q^(1/5)=exp(z/5). -/
noncomputable def ch02S2 (z : ℂ) : ℂ := thetaPhi (-Complex.exp (z / 5)) / thetaPhi (-Complex.exp (5 * z))

end RamanujanLostNotebook.PartI

end


