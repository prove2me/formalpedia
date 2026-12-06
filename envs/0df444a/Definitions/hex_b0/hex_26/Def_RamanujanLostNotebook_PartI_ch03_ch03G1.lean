-- Prove2me | Definitions.hex_b0.hex_26.Def_RamanujanLostNotebook_PartI_ch03_ch03G1
-- name    : RamanujanLostNotebook_PartI_ch03_ch03G1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:05:55.472445+00:00
-- url     : https://prove2.me/theorems/b0264828-2562-425f-8df6-cbc2b0f4fe7a
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 3: ch03G1
-- statement:
--   G₁(q) in (3.1.4), p. 86: q^{n²}/(q⁴;q⁴)_n summed over n≥0.
--   For |q|<1 each denominator is nonzero and the series converges absolutely;
--   statements establish Summable in their conclusions.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3.

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- G₁(q) in (3.1.4), p. 86: q^{n²}/(q⁴;q⁴)_n summed over n≥0.
For |q|<1 each denominator is nonzero and the series converges absolutely;
statements establish Summable in their conclusions. -/
noncomputable def ch03G1 (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n ^ 2) / qPoch (q ^ 4) (q ^ 4) n

end RamanujanLostNotebook.PartI

end


