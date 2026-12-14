-- Prove2me | Definitions.hex_cf.hex_00.Def_RamanujanLostNotebook_PartI_ch06_ch6ZeroExpansion
-- name    : RamanujanLostNotebook_PartI_ch06_ch6ZeroExpansion
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:49:57.755134+00:00
-- url     : https://prove2.me/theorems/cf007f5c-8a66-4934-ba1b-473f7201cfa8
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 6: ch6ZeroExpansion
-- statement:
--   The eleven displayed coefficients of (6.6.3), p.166. The finite prefix of length N is used only for 1≤N≤11; no coefficient is invented for the unprinted ellipsis. The last term 97763/a^11 is the editors’ extra term (p.168).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The eleven displayed coefficients of (6.6.3), p.166. The finite prefix of length N is used only for 1≤N≤11; no coefficient is invented for the unprinted ellipsis. The last term 97763/a^11 is the editors’ extra term (p.168). -/
noncomputable def ch6ZeroExpansion (a : ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N,
    (([1, -1, 2, -6, 21, -79, 311, -1266, 5289, -22553, 97763] : List ℝ).getD j 0) /
      a ^ (j + 1)

end RamanujanLostNotebook.PartI

end


