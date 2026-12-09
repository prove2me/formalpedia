-- Prove2me | Definitions.hex_90.hex_18.Def_RamanujanLostNotebook_PartI_ch01_ch1SqrtR
-- name    : RamanujanLostNotebook_PartI_ch01_ch1SqrtR
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:21:02.731972+00:00
-- url     : https://prove2.me/theorems/9018279e-e313-42ea-9fb1-13e402dc2aa2
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 1: ch1SqrtR
-- statement:
--   Coherent square root of R(exp t) for Entry 1.4.1, with exponential
--   prefactor exp(t/10) and factorwise product roots. For real t<0 this is the
--   positive root. For complex t it follows analytic continuation from q=0.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1.

import Mathlib
import Definitions.hex_07.hex_f3.Def_RamanujanLostNotebook_PartI_ch01_ch1SqrtPoch

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Coherent square root of R(exp t) for Entry 1.4.1, with exponential
prefactor exp(t/10) and factorwise product roots. For real t<0 this is the
positive root. For complex t it follows analytic continuation from q=0. -/
noncomputable def ch1SqrtR (t : ℂ) : ℂ :=
  Complex.exp (t / 10) *
    (ch1SqrtPoch (Complex.exp t) (Complex.exp (5 * t)) *
      ch1SqrtPoch (Complex.exp (4 * t)) (Complex.exp (5 * t))) /
    (ch1SqrtPoch (Complex.exp (2 * t)) (Complex.exp (5 * t)) *
      ch1SqrtPoch (Complex.exp (3 * t)) (Complex.exp (5 * t)))

end RamanujanLostNotebook.PartI

end


