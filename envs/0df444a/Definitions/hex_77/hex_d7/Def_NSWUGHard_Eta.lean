-- Prove2me | Definitions.hex_77.hex_d7.Def_NSWUGHard_Eta
-- name    : NSWUGHard_Eta
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:06.453656+00:00
-- url     : https://prove2.me/theorems/77d7fc17-6f60-5b7b-9fc8-2b2b4ccdf8c1
-- title:
--   The distributions eta and eta'_epsilon
-- statement:
--   $\eta$ is the uniform distribution on the nine tuples $(a,b,a+b,a+2b)\in\{0,1,2\}^4$ (arithmetic modulo $3$): $\eta(a,b,c,d)=1/9$ if $c=a+b$ and $d=a+2b$, and $0$ otherwise. With $\mu$ uniform on $\{0,1,2\}^4$, $\eta'_\varepsilon=(1-\varepsilon)\eta+\varepsilon\mu$.
-- source:
--   Vignesh Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture, arXiv:2605.27098v2, Section 3, p. 10 (PDF 10)

import Mathlib

noncomputable section
open Classical

namespace NSWUGHard

/-- **The distribution `η`** (arXiv:2605.27098v2, Section 3, p. 10): uniform on the nine tuples
`(a, b, a + b, a + 2b)` with `a, b ∈ {0, 1, 2}` and arithmetic modulo 3 (`Fin 3` arithmetic):
`η(a, b, c, d) = 1/9` if `c = a + b` and `d = a + 2b`, and `0` otherwise. Coordinates
`1, 2, 3, 4` of the paper are `0, 1, 2, 3` here. -/
def eta (w : Fin 4 → Fin 3) : ℝ :=
  if w 2 = w 0 + w 1 ∧ w 3 = w 0 + 2 * w 1 then 1 / 9 else 0

/-- `μ`, the uniform distribution on `{0, 1, 2}^4` (`μ(w) = 1/81`). -/
def mu4 (_w : Fin 4 → Fin 3) : ℝ := 1 / 81

/-- **The noisy distribution** `η'_ε = (1 − ε)η + εμ` (Section 3, p. 10). -/
def etaPrime (ε : ℝ) (w : Fin 4 → Fin 3) : ℝ := (1 - ε) * eta w + ε * mu4 w

end NSWUGHard


