-- Prove2me | Definitions.hex_b9.hex_28.Def_RamanujanLostNotebook_PartI_ch07_ch07LeastTerm
-- name    : RamanujanLostNotebook_PartI_ch07_ch07LeastTerm
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T05:07:24.710193+00:00
-- url     : https://prove2.me/theorems/b928f9e7-fa1d-4b41-88a1-ab2e706502d2
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 7: ch07LeastTerm
-- statement:
--   The infimum of the even-indexed terms a₂x²,a₄x⁴,…, interpreting the least-term claims (7.2.4), (7.3.9), (7.3.13) on their actual expansion index set. On x>0 these terms are positive and tend to infinity with the index, so the infimum is an attained minimum; attainment is included in the claims.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7.

import Mathlib
import Definitions.hex_ed.hex_9e.Def_RamanujanLostNotebook_PartI_ch07_ch07Coefficient

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The infimum of the even-indexed terms a₂x²,a₄x⁴,…, interpreting the least-term claims (7.2.4), (7.3.9), (7.3.13) on their actual expansion index set. On x>0 these terms are positive and tend to infinity with the index, so the infimum is an attained minimum; attainment is included in the claims. -/
noncomputable def ch07LeastTerm (k : ℕ) (χ : ℕ → ℝ) (x : ℝ) : ℝ :=
  sInf (Set.range (fun n : ℕ =>
    ch07Coefficient k χ (2 * n + 2) * x ^ (2 * n + 2)))

end RamanujanLostNotebook.PartI

end


