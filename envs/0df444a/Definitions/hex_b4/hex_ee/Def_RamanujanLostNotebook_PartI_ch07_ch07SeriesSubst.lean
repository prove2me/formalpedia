-- Prove2me | Definitions.hex_b4.hex_ee.Def_RamanujanLostNotebook_PartI_ch07_ch07SeriesSubst
-- name    : RamanujanLostNotebook_PartI_ch07_ch07SeriesSubst
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:56:58.785972+00:00
-- url     : https://prove2.me/theorems/b4ee9123-3143-442c-9e3e-a5df688cd990
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 7: ch07SeriesSubst
-- statement:
--   Coefficientwise substitution σ_T(∑ fₙXⁿ) = ∑ fₙ(T)Xⁿ; its Xᵐ coefficient is ∑_{n≤m} [X^{m−n}] fₙ(T).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7.

import Mathlib
import Definitions.hex_d2.hex_4d.Def_RamanujanLostNotebook_PartI_ch07_ch07RatSubst

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Coefficientwise substitution σ_T(∑ fₙXⁿ) = ∑ fₙ(T)Xⁿ; its Xᵐ coefficient is ∑_{n≤m} [X^{m−n}] fₙ(T). -/
noncomputable def ch07SeriesSubst (T F : PowerSeries (RatFunc ℚ)) : PowerSeries (RatFunc ℚ) :=
  PowerSeries.mk fun m : ℕ => ∑ n ∈ Finset.range (m + 1),
    PowerSeries.coeff (m - n) (ch07RatSubst T (PowerSeries.coeff n F))

end RamanujanLostNotebook.PartI

end


