-- Prove2me | Definitions.hex_67.hex_7c.Def_RamanujanLostNotebook_PartI_ch06_ch6P
-- name    : RamanujanLostNotebook_PartI_ch06_ch6P
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:57:47.070918+00:00
-- url     : https://prove2.me/theorems/677c8d50-5730-4c1b-a3e8-0cb55bee512c
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 6: ch6P
-- statement:
--   P(a,b,λ;q)=(−bq;q)_∞G(a,b,λ;q), (6.2.3), p.144. This is the printed product-times-series definition on its regular locus; no meromorphic extension at a zero finite denominator is stipulated.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6.

import Mathlib
import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- P(a,b,λ;q)=(−bq;q)_∞G(a,b,λ;q), (6.2.3), p.144. This is the printed product-times-series definition on its regular locus; no meromorphic extension at a zero finite denominator is stipulated. -/
noncomputable def ch6P (a b l q : ℂ) : ℂ := qPochInf (-b * q) q * ch6G a b l q

end RamanujanLostNotebook.PartI

end


