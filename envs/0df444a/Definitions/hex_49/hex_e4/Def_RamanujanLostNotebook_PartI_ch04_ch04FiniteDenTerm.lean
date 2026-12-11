-- Prove2me | Definitions.hex_49.hex_e4.Def_RamanujanLostNotebook_PartI_ch04_ch04FiniteDenTerm
-- name    : RamanujanLostNotebook_PartI_ch04_ch04FiniteDenTerm
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:00:23.05256+00:00
-- url     : https://prove2.me/theorems/49e4c246-b2db-4892-86a0-453ab30bec8a
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 4: ch04FiniteDenTerm
-- statement:
--   The unilateral summand (-1)^n q^((5 n²+B n+D)/2)/(q^r;q^5)_(n+1),
--   Section 4.5. All uses have r>0 and a nonnegative even exponent numerator.
--   For ‖q‖<1 the finite denominator never vanishes, including at q=0.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4.

import Mathlib
import Definitions.hex_92.hex_1d.Def_RamanujanLostNotebook_PartI_ch04_ch04AlternatingTerm
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The unilateral summand (-1)^n q^((5 n²+B n+D)/2)/(q^r;q^5)_(n+1),
Section 4.5. All uses have r>0 and a nonnegative even exponent numerator.
For ‖q‖<1 the finite denominator never vanishes, including at q=0. -/
def ch04FiniteDenTerm (r : ℕ) (B D : ℤ) (q : ℂ) (n : ℕ) : ℂ :=
  ch04AlternatingTerm 5 B D q (n : ℤ) / qPoch (q ^ r) (q ^ 5) (n + 1)

end RamanujanLostNotebook.PartI

end


