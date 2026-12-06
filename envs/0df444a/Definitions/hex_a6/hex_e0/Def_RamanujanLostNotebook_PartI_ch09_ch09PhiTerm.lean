-- Prove2me | Definitions.hex_a6.hex_e0.Def_RamanujanLostNotebook_PartI_ch09_ch09PhiTerm
-- name    : RamanujanLostNotebook_PartI_ch09_ch09PhiTerm
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:09:51.666229+00:00
-- url     : https://prove2.me/theorems/a6e0e75f-b164-4586-83fc-327d334c1615
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 9: ch09PhiTerm
-- statement:
--   The nth summand of phi(a), (9.2.1), printed p.224. The parameters
--   q,b,a are separate; all denominator regularity is imposed by each statement.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9.

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The nth summand of phi(a), (9.2.1), printed p.224. The parameters
q,b,a are separate; all denominator regularity is imposed by each statement. -/
noncomputable def ch09PhiTerm (q b a : ℂ) (n : ℕ) : ℂ :=
  (((a ^ n) * (q ^ ((n * (n + 1)) / 2))) / (qPoch (b * q) q n))

end RamanujanLostNotebook.PartI

end


