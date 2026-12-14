-- Prove2me | Definitions.hex_4d.hex_d9.Def_RamanujanLostNotebook_PartI_ch06_ch6LeastZero
-- name    : RamanujanLostNotebook_PartI_ch06_ch6LeastZero
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:57:47.398239+00:00
-- url     : https://prove2.me/theorems/4dd9118f-fe7b-4865-becb-bdce1a6ddd7f
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 6: ch6LeastZero
-- statement:
--   An actual least positive zero of the generalized continued fraction in the open unit disk: both series converge, the quotient is regular, the ordinary finite continued fraction tends to zero, and no smaller positive argument has a regular zero. These are conclusions, not premises of the asymptotic statements.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6.

import Mathlib
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_34.hex_a8.Def_RamanujanLostNotebook_PartI_ch06_ch6RRDen
import Definitions.hex_90.hex_32.Def_RamanujanLostNotebook_PartI_ch06_ch6RRNum
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- An actual least positive zero of the generalized continued fraction in the open unit disk: both series converge, the quotient is regular, the ordinary finite continued fraction tends to zero, and no smaller positive argument has a regular zero. These are conclusions, not premises of the asymptotic statements. -/
def ch6LeastZero (a r : ℝ) : Prop :=
  0 < r ∧ r < 1 ∧
  Summable (fun n : ℕ => (-(a : ℂ)) ^ n * (r : ℂ) ^ (n ^ 2) /
    qPoch (r : ℂ) (r : ℂ) n) ∧
  Summable (fun n : ℕ => (-(a : ℂ)) ^ n * (r : ℂ) ^ (n * (n + 1)) /
    qPoch (r : ℂ) (r : ℂ) n) ∧
  ch6RRNum a r = 0 ∧ ch6RRDen a r ≠ 0 ∧
  ch6HasCF false 1 (fun n => -(a : ℂ) * (r : ℂ) ^ n) (fun _ => 1) 0 ∧
  ∀ x : ℝ, 0 < x → x < r → ch6RRNum a x ≠ 0 ∨ ch6RRDen a x = 0

end RamanujanLostNotebook.PartI

end


