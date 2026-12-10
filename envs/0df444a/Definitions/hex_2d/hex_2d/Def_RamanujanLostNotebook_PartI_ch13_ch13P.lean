-- Prove2me | Definitions.hex_2d.hex_2d.Def_RamanujanLostNotebook_PartI_ch13_ch13P
-- name    : RamanujanLostNotebook_PartI_ch13_ch13P
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:26:06.747992+00:00
-- url     : https://prove2.me/theorems/2d2d849a-1217-4f79-986e-50c0e70bde91
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 13: ch13P
-- statement:
--   Polynomial p_n from (13.8.1), after the cancellation used in the proof of
--   Theorem 13.8.2. The product over h=j,...,n-1 is empty at j=n. The cancellation
--   retains removable singularities in a, unlike totalized evaluation of the printed quotient.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13.

import Mathlib
import Definitions.hex_88.hex_a9.Def_RamanujanLostNotebook_PartI_ch13_ch13Gaussian
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Polynomial p_n from (13.8.1), after the cancellation used in the proof of
Theorem 13.8.2. The product over h=j,...,n-1 is empty at j=n. The cancellation
retains removable singularities in a, unlike totalized evaluation of the printed quotient. -/
def ch13P (q : ℂ) (n : ℕ) (a : ℂ) : ℂ :=
  qPochInf (q ^ 2) (q ^ 2) *
    ∑ j ∈ Finset.range (n + 1), ch13Gaussian (q ^ 2) n j * q ^ (2 * j) *
      ∏ h ∈ Finset.Ico j n, (1 + a * q ^ (2 * h + 1))

end RamanujanLostNotebook.PartI

end


