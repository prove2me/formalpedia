-- Prove2me | Definitions.hex_19.hex_af.Def_LL_Decomp327a_delayTerm
-- name    : LL_Decomp327a_delayTerm
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-04T21:28:34.258496+00:00
-- url     : https://prove2.me/theorems/19af0fdc-d955-58ea-a0a7-57200aa3bedf
-- title:
--   Rosser's delay functions $f_n(s)$
-- statement:
--   For $n\in\mathbb N$ and real $s$: $f_0(s)=0$, $f_1(s)=\max(3-s,0)/s$, and for $n\ge0$, $f_{n+2}(s)=\frac1s\int_{t>a}f_{n+1}(t-1)\,dt$ with $a=\max(s,3)$ when $n+2$ is odd and $a=s$ when $n+2$ is even; the integral is the Lebesgue integral over the open half line, taken as $0$ when not integrable, and division by $s=0$ gives $0$.

import Mathlib

namespace LL_Decomp327a

noncomputable section

open Real Finset Classical

def delayTerm : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, s => max (3 - s) 0 / s
  | n + 2, s =>
      (∫ t in Set.Ioi (if (n + 2) % 2 = 1 then max s 3 else s),
        delayTerm (n + 1) (t - 1)) / s

end

end LL_Decomp327a


