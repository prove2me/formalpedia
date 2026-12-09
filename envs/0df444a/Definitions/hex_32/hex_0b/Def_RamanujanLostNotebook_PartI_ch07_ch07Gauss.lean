-- Prove2me | Definitions.hex_32.hex_0b.Def_RamanujanLostNotebook_PartI_ch07_ch07Gauss
-- name    : RamanujanLostNotebook_PartI_ch07_ch07Gauss
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:53:41.668709+00:00
-- url     : https://prove2.me/theorems/320b1445-762a-4f88-9207-a997b84ee45e
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 7: ch07Gauss
-- statement:
--   The complex Gauss sum ∑_{r=1}^{k-1}χ(r) exp(2πir/k), equation (7.3.1). Statements use k≥3.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The complex Gauss sum ∑_{r=1}^{k-1}χ(r) exp(2πir/k), equation (7.3.1). Statements use k≥3. -/
noncomputable def ch07Gauss (k : ℕ) (χ : ℕ → ℝ) : ℂ :=
  ∑ r ∈ Finset.Icc 1 (k - 1),
    (χ r : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (k : ℂ))

end RamanujanLostNotebook.PartI

end


