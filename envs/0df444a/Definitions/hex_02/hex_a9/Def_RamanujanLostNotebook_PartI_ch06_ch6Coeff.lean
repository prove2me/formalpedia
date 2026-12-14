-- Prove2me | Definitions.hex_02.hex_a9.Def_RamanujanLostNotebook_PartI_ch06_ch6Coeff
-- name    : RamanujanLostNotebook_PartI_ch06_ch6Coeff
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:49:51.485871+00:00
-- url     : https://prove2.me/theorems/02a9d773-f61a-4b25-9a84-7e33f4bf6e0f
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 6: ch6Coeff
-- statement:
--   Coefficient c_n in 1/((ax;q)_∞(bx;q)_∞), (6.2.15), p.148, computed by the finite Cauchy product from (6.2.18)–(6.2.20). It is an exact coefficient for all n, not a truncated analytic approximation. The q-disk ensures the finite q-Pochhammer denominators do not vanish.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6.

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Coefficient c_n in 1/((ax;q)_∞(bx;q)_∞), (6.2.15), p.148, computed by the finite Cauchy product from (6.2.18)–(6.2.20). It is an exact coefficient for all n, not a truncated analytic approximation. The q-disk ensures the finite q-Pochhammer denominators do not vanish. -/
noncomputable def ch6Coeff (a b q : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    a ^ (n - k) * b ^ k / (qPoch q q (n - k) * qPoch q q k)

end RamanujanLostNotebook.PartI

end


