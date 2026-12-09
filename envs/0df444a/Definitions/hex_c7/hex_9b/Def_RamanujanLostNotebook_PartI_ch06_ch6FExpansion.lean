-- Prove2me | Definitions.hex_c7.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6FExpansion
-- name    : RamanujanLostNotebook_PartI_ch06_ch6FExpansion
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:49:49.577651+00:00
-- url     : https://prove2.me/theorems/c79bdcca-43da-4c1b-8c4e-1fe4cda530e9
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 6: ch6FExpansion
-- statement:
--   The eleven displayed inverse-power coefficients of f(a), (6.6.8), p.167. Only this finite prefix is encoded.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The eleven displayed inverse-power coefficients of f(a), (6.6.8), p.167. Only this finite prefix is encoded. -/
noncomputable def ch6FExpansion (a : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 11,
    (([1, -1, 2, -6, 21, -79, 311, -1265, 5275, -22431, 96900] : List ℝ).getD j 0) /
      a ^ (j + 1)

end RamanujanLostNotebook.PartI

end


