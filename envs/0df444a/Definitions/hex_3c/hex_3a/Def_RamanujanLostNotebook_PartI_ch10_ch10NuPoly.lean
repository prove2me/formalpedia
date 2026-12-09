-- Prove2me | Definitions.hex_3c.hex_3a.Def_RamanujanLostNotebook_PartI_ch10_ch10NuPoly
-- name    : RamanujanLostNotebook_PartI_ch10_ch10NuPoly
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:31:53.392626+00:00
-- url     : https://prove2.me/theorems/3c3a9198-1e7e-4495-97dd-196319541f2a
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 10: ch10NuPoly
-- statement:
--   The polynomial numerator nu(N) of (10.2.1), p.242, after clearing
--   (q;q)_N term by term. The jth term is q^(j²) times the factors with j<k≤N.
--   This division-free expression is defined for every complex q, including roots
--   of unity; nu(0)=1. It restores the full polynomial domain of (10.2.2).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 10.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The polynomial numerator nu(N) of (10.2.1), p.242, after clearing
(q;q)_N term by term. The jth term is q^(j²) times the factors with j<k≤N.
This division-free expression is defined for every complex q, including roots
of unity; nu(0)=1. It restores the full polynomial domain of (10.2.2). -/
noncomputable def ch10NuPoly (q : ℂ) (N : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (N + 1),
    q ^ (j ^ 2) * ∏ k ∈ Finset.Icc (j + 1) N, (1 - q ^ k)

end RamanujanLostNotebook.PartI

end


