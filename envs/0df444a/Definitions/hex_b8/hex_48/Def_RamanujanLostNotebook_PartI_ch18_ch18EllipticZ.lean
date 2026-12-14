-- Prove2me | Definitions.hex_b8.hex_48.Def_RamanujanLostNotebook_PartI_ch18_ch18EllipticZ
-- name    : RamanujanLostNotebook_PartI_ch18_ch18EllipticZ
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:33:31.024893+00:00
-- url     : https://prove2.me/theorems/b848ae93-c262-4119-afb3-ed901677af14
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 18: ch18EllipticZ
-- statement:
--   The normalized complete elliptic integral z=₂F₁(1/2,1/2;1;x),
--   printed pp.398–399. The binomial coefficient formula is its defining power
--   series: sum binom(2n,n)² x^n/16^n. It is used only at 0<x<1.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The normalized complete elliptic integral z=₂F₁(1/2,1/2;1;x),
printed pp.398–399. The binomial coefficient formula is its defining power
series: sum binom(2n,n)² x^n/16^n. It is used only at 0<x<1. -/
noncomputable def ch18EllipticZ (x : ℝ) : ℝ :=
  ∑' n : ℕ, ((Nat.choose (2 * n) n : ℝ) ^ 2 / (16 : ℝ) ^ n) * x ^ n

end RamanujanLostNotebook.PartI

end


