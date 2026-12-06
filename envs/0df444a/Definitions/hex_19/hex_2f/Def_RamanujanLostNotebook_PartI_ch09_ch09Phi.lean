-- Prove2me | Definitions.hex_19.hex_2f.Def_RamanujanLostNotebook_PartI_ch09_ch09Phi
-- name    : RamanujanLostNotebook_PartI_ch09_ch09Phi
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:12:41.867055+00:00
-- url     : https://prove2.me/theorems/192f256e-5dd8-4698-911b-094b0f592e6d
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 9: ch09Phi
-- statement:
--   The entire-in-a series phi(a) in (9.2.1), p.224, on |q|<1 with
--   (bq;q)_n nonzero for all n. This is unrelated to Ramanujan's theta function phi(q).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9.

import Mathlib
import Definitions.hex_a6.hex_e0.Def_RamanujanLostNotebook_PartI_ch09_ch09PhiTerm

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The entire-in-a series phi(a) in (9.2.1), p.224, on |q|<1 with
(bq;q)_n nonzero for all n. This is unrelated to Ramanujan's theta function phi(q). -/
noncomputable def ch09Phi (q b a : ℂ) : ℂ :=
  ∑' n : ℕ, ch09PhiTerm q b a n

end RamanujanLostNotebook.PartI

end


