-- Prove2me | Definitions.hex_87.hex_ab.Def_RamanujanLostNotebook_PartI_ch07_ch07EvenModel
-- name    : RamanujanLostNotebook_PartI_ch07_ch07EvenModel
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:57:00.138992+00:00
-- url     : https://prove2.me/theorems/87ab7361-b9fe-404a-b78e-88d4b63484e7
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 7: ch07EvenModel
-- statement:
--   The positive comparison function of Theorem 7.3.1: a finite product of |1−exp(2πir/k)|^{-χ(r)/2}, multiplied by exp(−M₂x/(4k)). Only k>3 and 1≤r<k are used.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7.

import Mathlib
import Definitions.hex_c3.hex_00.Def_RamanujanLostNotebook_PartI_ch07_ch07Moment

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The positive comparison function of Theorem 7.3.1: a finite product of |1−exp(2πir/k)|^{-χ(r)/2}, multiplied by exp(−M₂x/(4k)). Only k>3 and 1≤r<k are used. -/
noncomputable def ch07EvenModel (k : ℕ) (χ : ℕ → ℝ) (x : ℝ) : ℝ :=
  (∏ r ∈ Finset.Icc 1 (k - 1),
    Real.rpow ‖(1 : ℂ) - Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (k : ℂ))‖ (-χ r / 2)) *
    Real.exp (-ch07Moment k χ 2 * x / (4 * (k : ℝ)))

end RamanujanLostNotebook.PartI

end


