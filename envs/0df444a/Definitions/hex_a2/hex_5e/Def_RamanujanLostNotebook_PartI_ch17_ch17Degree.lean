-- Prove2me | Definitions.hex_a2.hex_5e.Def_RamanujanLostNotebook_PartI_ch17_ch17Degree
-- name    : RamanujanLostNotebook_PartI_ch17_ch17Degree
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:08:35.62592+00:00
-- url     : https://prove2.me/theorems/a25e7559-3007-4c74-b5fa-c7fe13df61d0
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 17: ch17Degree
-- statement:
--   The degree-n relation (17.1.2), p.374, on squared moduli a,b.
--   Statements separately require 0<a,b<1. All four elliptic integrals are then
--   finite and positive; the equality says the complementary-to-primary
--   period ratio for b is n times the corresponding ratio for a.
--   This is a period condition, not an algebraic identity being assumed.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17.

import Mathlib
import Definitions.hex_51.hex_21.Def_RamanujanLostNotebook_PartI_ch17_ch17K

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The degree-n relation (17.1.2), p.374, on squared moduli a,b.
Statements separately require 0<a,b<1. All four elliptic integrals are then
finite and positive; the equality says the complementary-to-primary
period ratio for b is n times the corresponding ratio for a.
This is a period condition, not an algebraic identity being assumed. -/
noncomputable def ch17Degree (n : ℕ) (a b : ℝ) : Prop :=
  (n : ℝ) * ch17K (1 - a) / ch17K a = ch17K (1 - b) / ch17K b

end RamanujanLostNotebook.PartI

end


