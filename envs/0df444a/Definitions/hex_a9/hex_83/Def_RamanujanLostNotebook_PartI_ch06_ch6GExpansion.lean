-- Prove2me | Definitions.hex_a9.hex_83.Def_RamanujanLostNotebook_PartI_ch06_ch6GExpansion
-- name    : RamanujanLostNotebook_PartI_ch06_ch6GExpansion
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:49:46.739588+00:00
-- url     : https://prove2.me/theorems/a9832475-5d6d-4d2e-b1a4-eafd64d9ca7d
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 6: ch6GExpansion
-- statement:
--   The eleven displayed inverse-power coefficients of g(a), (6.6.11), p.168, ending in 97760/a^11. Only this finite prefix is encoded.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The eleven displayed inverse-power coefficients of g(a), (6.6.11), p.168, ending in 97760/a^11. Only this finite prefix is encoded. -/
noncomputable def ch6GExpansion (a : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 11,
    (([1, -1, 2, -6, 21, -79, 311, -1266, 5289, -22553, 97760] : List ℝ).getD j 0) /
      a ^ (j + 1)

end RamanujanLostNotebook.PartI

end


