-- Prove2me | Definitions.hex_2d.hex_f3.Def_RamanujanLostNotebook_PartII_ch02_ch02ScaledPoch
-- name    : RamanujanLostNotebook_PartII_ch02_ch02ScaledPoch
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:28:33.723323+00:00
-- url     : https://prove2.me/theorems/2df32c22-ddce-4114-ad37-04b5aaab0588
-- title:
--   Ramanujan's Lost Notebook Part II, Ch. 2: ch02ScaledPoch
-- statement:
--   The scaled finite q-Pochhammer product ∏_{k=0}^{n-1}(x-yq^k).
--   For x≠0 this equals x^n(y/x;q)_n; the polynomial also specifies the
--   removable x=0 value. Used for the scaled numerators of Entries 2.2.3 and
--   2.3.5 (printed pp.46,50), without interpreting division by zero.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 2.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartII

/-- The scaled finite q-Pochhammer product ∏_{k=0}^{n-1}(x-yq^k).
For x≠0 this equals x^n(y/x;q)_n; the polynomial also specifies the
removable x=0 value. Used for the scaled numerators of Entries 2.2.3 and
2.3.5 (printed pp.46,50), without interpreting division by zero. -/
def ch02ScaledPoch (x y q : ℂ) (n : ℕ) : ℂ :=
  ∏ k ∈ Finset.range n, (x - y * q ^ k)

end RamanujanLostNotebook.PartII

end


