-- Prove2me | Definitions.hex_ed.hex_97.Def_RamanujanLostNotebook_PartI_ch02_ch02FReal
-- name    : RamanujanLostNotebook_PartI_ch02_ch02FReal
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:29:16.516436+00:00
-- url     : https://prove2.me/theorems/ed971bd8-2895-4e6c-bfbf-ac2383324503
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 2: ch02FReal
-- statement:
--   Real value of the book f(-q)=(q;q)_infinity on -1<q<1, using the approved product. In particular ch02FReal(-q) represents f(q), not f(-q).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2.

import Mathlib
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Real value of the book f(-q)=(q;q)_infinity on -1<q<1, using the approved product. In particular ch02FReal(-q) represents f(q), not f(-q). -/
noncomputable def ch02FReal (q : ℝ) : ℝ := (eulerF (q : ℂ)).re

end RamanujanLostNotebook.PartI

end


