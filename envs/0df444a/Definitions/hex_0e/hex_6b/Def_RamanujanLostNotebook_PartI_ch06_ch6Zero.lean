-- Prove2me | Definitions.hex_0e.hex_6b.Def_RamanujanLostNotebook_PartI_ch06_ch6Zero
-- name    : RamanujanLostNotebook_PartI_ch06_ch6Zero
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:00:04.91968+00:00
-- url     : https://prove2.me/theorems/0e6b65df-3f0d-456d-a018-eae68f18bd1e
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 6: ch6Zero
-- statement:
--   Infimum of the positive regular zeros in the analytic disk of (6.6.1). If the set is empty the infimum is a junk value; each asymptotic theorem concludes that ch6Zero is an actual least zero for all sufficiently large positive a.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6.

import Mathlib
import Definitions.hex_34.hex_a8.Def_RamanujanLostNotebook_PartI_ch06_ch6RRDen
import Definitions.hex_90.hex_32.Def_RamanujanLostNotebook_PartI_ch06_ch6RRNum

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Infimum of the positive regular zeros in the analytic disk of (6.6.1). If the set is empty the infimum is a junk value; each asymptotic theorem concludes that ch6Zero is an actual least zero for all sufficiently large positive a. -/
noncomputable def ch6Zero (a : ℝ) : ℝ :=
  sInf {q : ℝ | 0 < q ∧ q < 1 ∧ ch6RRNum a q = 0 ∧ ch6RRDen a q ≠ 0}

end RamanujanLostNotebook.PartI

end


