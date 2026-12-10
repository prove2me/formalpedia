-- Prove2me | Definitions.hex_4c.hex_75.Def_RamanujanLostNotebook_PartI_ch02_ch02Aprime
-- name    : RamanujanLostNotebook_PartI_ch02_ch02Aprime
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:33:07.347088+00:00
-- url     : https://prove2.me/theorems/4c75f471-c25f-4069-b1e4-0cb585aba4fb
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 2: ch02Aprime
-- statement:
--   A-prime from (2.3.28), p.69: its sixth power is the eta quotient in Lemma 2.2.3 at q=exp(-2pi sqrt(n)).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2.

import Mathlib
import Definitions.hex_ed.hex_97.Def_RamanujanLostNotebook_PartI_ch02_ch02FReal

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- A-prime from (2.3.28), p.69: its sixth power is the eta quotient in Lemma 2.2.3 at q=exp(-2pi sqrt(n)). -/
noncomputable def ch02Aprime (n : ℝ) : ℝ :=
  Real.exp (Real.pi * Real.sqrt n / 3) *
    ch02FReal (Real.exp (-2 * Real.pi * Real.sqrt n)) /
    ch02FReal (Real.exp (-10 * Real.pi * Real.sqrt n))

end RamanujanLostNotebook.PartI

end


