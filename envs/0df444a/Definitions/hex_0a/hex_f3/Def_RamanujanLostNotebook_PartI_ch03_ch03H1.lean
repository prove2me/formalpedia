-- Prove2me | Definitions.hex_0a.hex_f3.Def_RamanujanLostNotebook_PartI_ch03_ch03H1
-- name    : RamanujanLostNotebook_PartI_ch03_ch03H1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:06:06.278712+00:00
-- url     : https://prove2.me/theorems/0af31794-b944-47a0-9dbe-cb6c8f5e9623
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 3: ch03H1
-- statement:
--   H₁(q) in (3.1.4), p. 86: q^{n(n+2)}/(q⁴;q⁴)_n summed over n≥0.
--   Its denominator has base q⁴, which must not be confused with (q;q)_n.
--   Summability on the unit disc is a conclusion-side obligation.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3.

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- H₁(q) in (3.1.4), p. 86: q^{n(n+2)}/(q⁴;q⁴)_n summed over n≥0.
Its denominator has base q⁴, which must not be confused with (q;q)_n.
Summability on the unit disc is a conclusion-side obligation. -/
noncomputable def ch03H1 (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n * (n + 2)) / qPoch (q ^ 4) (q ^ 4) n

end RamanujanLostNotebook.PartI

end


