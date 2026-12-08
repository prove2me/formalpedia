-- Prove2me | Definitions.hex_44.hex_3e.Def_Prove2MeZengUnscaled
-- name    : Prove2MeZengUnscaled
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:55:42.026727+00:00
-- url     : https://prove2.me/theorems/443e0269-ba3e-590a-bee6-05081ddd7499
-- title:
--   Zeng’s strict interlacing for the unscaled row polynomials — definitions
-- statement:
--   A finite q-Pochhammer symbol multiplies 1−a qʲ over j from zero to k−1. The normalizer bₖ is the product of the symbols at a=q and a=c. The unscaled row has the literal coefficients from the source.
-- source:
--   Jiang Zeng, arXiv:2610.28691v2, equations (1.3), (9.1)–(9.2), Theorem 9.3 and concluding Question 1, https://arxiv.org/abs/2610.28691v2

import Mathlib

namespace Prove2MeZengUnscaled

noncomputable def qPochhammer (a q : ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (1-a*q^j)

noncomputable def b (q c : ℝ) (k : ℕ) : ℝ :=
  qPochhammer q q k * qPochhammer c q k

noncomputable def row (q c : ℝ) (n : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (n+1),
    Polynomial.monomial k (q^(k*(k-1))*b q c n / (b q c k * b q c (n-k)))

end Prove2MeZengUnscaled


