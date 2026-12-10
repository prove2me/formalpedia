-- Prove2me | Definitions.hex_22.hex_57.Def_RamanujanLostNotebook_PartI_ch13_ch13PBar
-- name    : RamanujanLostNotebook_PartI_ch13_ch13PBar
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:26:06.642985+00:00
-- url     : https://prove2.me/theorems/22571169-810f-468a-ae82-55adb54d8148
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 13: ch13PBar
-- statement:
--   Barred p_n, (13.8.5). Unlike p_n it has no q^(2j) weight.
--   Both families include the same infinite prefactor (q^2;q^2)_infinity.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13.

import Mathlib
import Definitions.hex_88.hex_a9.Def_RamanujanLostNotebook_PartI_ch13_ch13Gaussian
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Barred p_n, (13.8.5). Unlike p_n it has no q^(2j) weight.
Both families include the same infinite prefactor (q^2;q^2)_infinity. -/
def ch13PBar (q : ℂ) (n : ℕ) (a : ℂ) : ℂ :=
  qPochInf (q ^ 2) (q ^ 2) *
    ∑ j ∈ Finset.range (n + 1), ch13Gaussian (q ^ 2) n j *
      ∏ h ∈ Finset.Ico j n, (1 + a * q ^ (2 * h + 1))

end RamanujanLostNotebook.PartI

end


