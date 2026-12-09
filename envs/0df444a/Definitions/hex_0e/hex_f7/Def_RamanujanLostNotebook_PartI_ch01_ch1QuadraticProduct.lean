-- Prove2me | Definitions.hex_0e.hex_f7.Def_RamanujanLostNotebook_PartI_ch01_ch1QuadraticProduct
-- name    : RamanujanLostNotebook_PartI_ch01_ch1QuadraticProduct
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:13:07.697977+00:00
-- url     : https://prove2.me/theorems/0ef7985f-48b4-433c-bae1-994299ab6066
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 1: ch1QuadraticProduct
-- statement:
--   Product of `1+c q^n+q^(2n)` along n=start+step*k, k≥0.
--   Section 1.4 uses (step,start)=(1,1); Section 1.7 uses (2,1) for
--   positive odd n and (2,2) for positive even n. No n=0 factor is included.
--   Each theorem explicitly concludes convergence on its stated disk.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Product of `1+c q^n+q^(2n)` along n=start+step*k, k≥0.
Section 1.4 uses (step,start)=(1,1); Section 1.7 uses (2,1) for
positive odd n and (2,2) for positive even n. No n=0 factor is included.
Each theorem explicitly concludes convergence on its stated disk. -/
noncomputable def ch1QuadraticProduct (q c : ℂ) (step start : ℕ) : ℂ :=
  ∏' k : ℕ, (1 + c * q ^ (start + step * k) + q ^ (2 * (start + step * k)))

end RamanujanLostNotebook.PartI

end


