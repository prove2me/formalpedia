-- Prove2me | Definitions.hex_c9.hex_70.Def_RamanujanLostNotebook_PartI_ch03_ch03RRF
-- name    : RamanujanLostNotebook_PartI_ch03_ch03RRF
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:14:22.632583+00:00
-- url     : https://prove2.me/theorems/c9702774-1175-4b3c-9bdf-eac5f0748d48
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 3: ch03RRF
-- statement:
--   F(q) of (3.1.2), p. 85: the limit of the normalized Rogers–Ramanujan
--   continued fraction with partial numerators q^k, k≥1. This definition uses
--   continuants, independently of the Rogers series and Euler products.
--   At q=0 all normalized convergents equal 1.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3.

import Mathlib
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- F(q) of (3.1.2), p. 85: the limit of the normalized Rogers–Ramanujan
continued fraction with partial numerators q^k, k≥1. This definition uses
continuants, independently of the Rogers series and Euler products.
At q=0 all normalized convergents equal 1. -/
noncomputable def ch03RRF (q : ℂ) : ℂ :=
  ch03SequenceValue (ch03Convergent (fun k : ℕ => q ^ k))

end RamanujanLostNotebook.PartI

end


