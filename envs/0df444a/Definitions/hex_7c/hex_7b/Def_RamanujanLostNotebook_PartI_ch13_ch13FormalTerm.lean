-- Prove2me | Definitions.hex_7c.hex_7b.Def_RamanujanLostNotebook_PartI_ch13_ch13FormalTerm
-- name    : RamanujanLostNotebook_PartI_ch13_ch13FormalTerm
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:25:46.887201+00:00
-- url     : https://prove2.me/theorems/7c7b41e4-2232-42b5-87bd-ad31e022ad54
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 13: ch13FormalTerm
-- statement:
--   Explicit coefficient of z^N in (13.5.2). Expand W(z)^n by the generalized
--   binomial formula and the shifted Euler product by its Euler coefficients. The combined
--   q-exponent n(n+1)+r(n+1)+r(r-1)/2 is nonnegative for r=N-j>=0.
--   Taking each coefficient separately avoids treating the bilateral formal sum as a tsum
--   in a discrete power-series topology.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13.

import Mathlib
import Definitions.hex_cb.hex_38.Def_RamanujanLostNotebook_PartI_ch13_ch13Falling
import Definitions.hex_26.hex_77.Def_RamanujanLostNotebook_PartI_ch13_ch13Partitions
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Explicit coefficient of z^N in (13.5.2). Expand W(z)^n by the generalized
binomial formula and the shifted Euler product by its Euler coefficients. The combined
q-exponent n(n+1)+r(n+1)+r(r-1)/2 is nonnegative for r=N-j>=0.
Taking each coefficient separately avoids treating the bilateral formal sum as a tsum
in a discrete power-series topology. -/
def ch13FormalTerm (q : ℂ) (y : ℕ → ℂ) (N : ℕ) (n : ℤ) : ℂ :=
    ∑ j ∈ Finset.range (N + 1),
      ∑ t ∈ ch13Partitions j,
        (-1 : ℂ) ^ n * (-1 : ℂ) ^ (N - j + ∑ i : Fin j, (t i).val) *
        ch13Falling n (∑ i : Fin j, (t i).val) *
        (∏ i : Fin j, y (i.val + 1) ^ (t i).val) *
        q ^ (n * n + n + ((N - j : ℕ) : ℤ) * (n + 1) +
          (((N - j) * (N - j - 1) / 2 : ℕ) : ℤ)).toNat /
        (qPoch q q (N - j) * ∏ i : Fin j, ((Nat.factorial (t i).val : ℕ) : ℂ))

end RamanujanLostNotebook.PartI

end


