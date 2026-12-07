-- Prove2me | Definitions.hex_38.hex_df.Def_RamanujanLostNotebook_PartI_ch02_ch02Branch1
-- name    : RamanujanLostNotebook_PartI_ch02_ch02Branch1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:28:50.514363+00:00
-- url     : https://prove2.me/theorems/38df0f22-968d-4860-9cb4-f4be7dfd4efa
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 2: ch02Branch1
-- statement:
--   Sign for the two real quadratic branches in Entry 2.5.1(iv) and Entry 2.6.2. The switch exp(-pi sqrt(2/5)) is our proposed correction, numerically checked, not proved here; at the switch the relevant radical vanishes.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Sign for the two real quadratic branches in Entry 2.5.1(iv) and Entry 2.6.2. The switch exp(-pi sqrt(2/5)) is our proposed correction, numerically checked, not proved here; at the switch the relevant radical vanishes. -/
noncomputable def ch02Branch1 (q : ℝ) : ℝ :=
  if q ≤ Real.exp (-Real.pi * Real.sqrt (2 / 5 : ℝ)) then 1 else -1

end RamanujanLostNotebook.PartI

end


