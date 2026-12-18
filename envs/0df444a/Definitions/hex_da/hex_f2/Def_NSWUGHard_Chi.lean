-- Prove2me | Definitions.hex_da.hex_f2.Def_NSWUGHard_Chi
-- name    : NSWUGHard_Chi
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:48.162013+00:00
-- url     : https://prove2.me/theorems/daf20ea3-d441-56cd-8706-309716e89494
-- title:
--   The function chi
-- statement:
--   $\chi:\{0,1,2\}^4\to[4]_0$, $\chi(y)$ is the first coordinate $t\in\{1,2,3,4\}$ with $y_t=0$, and $0$ if no coordinate is $0$.
-- source:
--   Vignesh Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture, arXiv:2605.27098v2, proof of Theorem 3.4, p. 11 (PDF 11)

import Mathlib

noncomputable section
open Classical

namespace NSWUGHard

/-- **The function `χ : {0,1,2}^4 → [4]_0`** (proof of Theorem 3.4, arXiv:2605.27098v2, p. 11):
`χ(y)` is the first coordinate `t ∈ {1, 2, 3, 4}` with `y_t = 0`, and `0` if there is none. The
paper's coordinates `1, …, 4` are `y 0, …, y 3` here; the returned value is the paper's index. -/
def chi (y : Fin 4 → Fin 3) : ℕ :=
  if y 0 = 0 then 1 else if y 1 = 0 then 2 else if y 2 = 0 then 3 else if y 3 = 0 then 4 else 0

end NSWUGHard


