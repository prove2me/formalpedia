-- Prove2me | Definitions.hex_70.hex_93.Def_RandRegSparse_Fdp
-- name    : RandRegSparse_Fdp
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T22:33:14.017165+00:00
-- url     : https://prove2.me/theorems/7093b363-c9ae-5de2-96c9-be0ddbda6406
-- title:
--   $F_{d,p}(t)$ and $F^*_{d,p}=\max_{t\in[0,1]}F_{d,p}(t)$
-- statement:
--   $F_{d,p}(t)=tdp(1-pt)^{d-1}+(1-pt)^d+\bigl(1-(1-pt)^{d-1}p\bigr)^d-1$ and $F^*_{d,p}=\max_{t\in[0,1]}F_{d,p}(t)$.
--
--   **Formalization Note** $d\in\mathbb N$, and $d-1$ is natural subtraction, which changes nothing: at $d=0$ both readings give $F_{0,p}\equiv1$. $F^*$ is the supremum of the image of $[0,1]$, which is attained by continuity.
-- source:
--   Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network Designs, arXiv:2606.14995v2, Section 4.3.2, p. 22

import Mathlib

/-!
# `F_{d,p}` and `F*_{d,p}` (Section 4.3.2)

Li, Niu, Wei and Xu, *Optimality of Random Regular Graphs in Sparse Network Designs*,
arXiv:2606.14995v2, Section 4.3.2, p. 22:
`F_{d,p}(t) = t d p (1 − pt)^{d−1} + (1 − pt)^d + (1 − (1 − pt)^{d−1} p)^d − 1` and
`F*_{d,p} = max_{t ∈ [0,1]} F_{d,p}(t)`.

**Formalization Note.** `d : ℕ` and the exponent `d − 1` is natural subtraction; at `d = 0` it is
`0`, which gives `F_{0,p} ≡ 1`, the same value as the printed formula (the first term carries the
factor `d = 0` and `(·)^0 = 1`). `F*` is the supremum of the image of the compact interval
`[0, 1]` under the continuous `F_{d,p}`: a nonempty bounded set whose supremum is attained, i.e.
the paper's maximum.
-/

namespace RandRegSparse

/-- `F_{d,p}(t)`. -/
noncomputable def Fdp (d : ℕ) (p t : ℝ) : ℝ :=
  t * d * p * (1 - p * t) ^ (d - 1) + (1 - p * t) ^ d + (1 - (1 - p * t) ^ (d - 1) * p) ^ d - 1

/-- `F*_{d,p} = max_{t ∈ [0,1]} F_{d,p}(t)`. -/
noncomputable def FdpStar (d : ℕ) (p : ℝ) : ℝ :=
  sSup (Fdp d p '' Set.Icc 0 1)

end RandRegSparse


