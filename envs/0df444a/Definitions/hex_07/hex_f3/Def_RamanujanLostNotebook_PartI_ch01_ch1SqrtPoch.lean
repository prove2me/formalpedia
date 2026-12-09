-- Prove2me | Definitions.hex_07.hex_f3.Def_RamanujanLostNotebook_PartI_ch01_ch1SqrtPoch
-- name    : RamanujanLostNotebook_PartI_ch01_ch1SqrtPoch
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:16:26.499068+00:00
-- url     : https://prove2.me/theorems/07f3ad4c-d588-47ce-bd8c-76029623bce3
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 1: ch1SqrtPoch
-- statement:
--   The analytic square root of a q-product, normalized to 1 at a=0:
--   product of the principal square roots of its factors. Only |a|<1, |q|<1
--   is used, so every factor has positive real part and avoids the branch cut.
--   This encodes the coherent square roots implicit in Section 1.4, not the
--   principal square root of the final infinite product.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1.

import Mathlib
import Definitions.hex_e0.hex_07.Def_RamanujanLostNotebook_PartI_ch01_ch1SquareRoot

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The analytic square root of a q-product, normalized to 1 at a=0:
product of the principal square roots of its factors. Only |a|<1, |q|<1
is used, so every factor has positive real part and avoids the branch cut.
This encodes the coherent square roots implicit in Section 1.4, not the
principal square root of the final infinite product. -/
noncomputable def ch1SqrtPoch (a q : ℂ) : ℂ :=
  ∏' k : ℕ, ch1SquareRoot (1 - a * q ^ k)

end RamanujanLostNotebook.PartI

end


