-- Prove2me | Definitions.hex_95.hex_fc.Def_RamanujanLostNotebook_PartI_ch08_ch08C0
-- name    : RamanujanLostNotebook_PartI_ch08_ch08C0
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:58:08.53796+00:00
-- url     : https://prove2.me/theorems/95fc8a33-2a25-4da9-adb9-ffedf4ea4fe2
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 8: ch08C0
-- statement:
--   Constant coefficient of the solution expansion (8.5.3), p.214.
--   It is used only where 1-lambda*phi0 is nonzero.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 8.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Constant coefficient of the solution expansion (8.5.3), p.214.
It is used only where 1-lambda*phi0 is nonzero. -/
noncomputable def ch08C0 (lambda phi0 : ℝ) : ℝ :=
  1 - phi0 / (1 - lambda * phi0)

end RamanujanLostNotebook.PartI

end


