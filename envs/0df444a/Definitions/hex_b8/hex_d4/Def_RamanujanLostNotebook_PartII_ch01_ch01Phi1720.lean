-- Prove2me | Definitions.hex_b8.hex_d4.Def_RamanujanLostNotebook_PartII_ch01_ch01Phi1720
-- name    : RamanujanLostNotebook_PartII_ch01_ch01Phi1720
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:47:14.364722+00:00
-- url     : https://prove2.me/theorems/b8d41988-2564-45da-ad66-2fb64ed15a87
-- title:
--   Ramanujan's Lost Notebook Part II, Ch. 1: ch01Phi1720
-- statement:
--   Chapter-local series of Entry 1.7.20 (printed p. 42):
--   `φ(a) = ∑_{j ≥ 0} a^j q^{m j^2 + n j} / (q; q)_j` for nonnegative integers `m, n`.
--   Domain: `‖q‖ < 1`, and additionally `‖a q^n‖ < 1` when `m = 0` (then the series is
--   `∑ (a q^n)^j / (q; q)_j`, divergent outside that disc); for `m ≥ 1` it converges for every `a`.
--   Outside the domain the value is Lean's junk `tsum`.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch

noncomputable section

namespace RamanujanLostNotebook.PartII

/-- Chapter-local series of Entry 1.7.20 (printed p. 42):
`φ(a) = ∑_{j ≥ 0} a^j q^{m j^2 + n j} / (q; q)_j` for nonnegative integers `m, n`.
Domain: `‖q‖ < 1`, and additionally `‖a q^n‖ < 1` when `m = 0` (then the series is
`∑ (a q^n)^j / (q; q)_j`, divergent outside that disc); for `m ≥ 1` it converges for every `a`.
Outside the domain the value is Lean's junk `tsum`. -/
def ch01Phi1720 (m n : ℕ) (q a : ℂ) : ℂ :=
  ∑' j : ℕ, a ^ j * q ^ (m * j ^ 2 + n * j) / qPoch q q j

end RamanujanLostNotebook.PartII

end


