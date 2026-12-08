-- Prove2me | Definitions.hex_66.hex_f3.Def_DIQKDCollective_Bound
-- name    : DIQKDCollective_Bound
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:07.974385+00:00
-- url     : https://prove2.me/theorems/66f382e6-942f-5cb9-a8f6-068f9449fe3f
-- title:
--   The bound function $F(s)=h\big((1+\sqrt{(s/2)^2-1})/2\big)$ and the rate $r_{DW}=1-h(Q)-F(S)$
-- statement:
--   With $h(x)=-x\log_2x-(1-x)\log_2(1-x)$ the binary entropy in bits (the published `WildeQIT.binaryEntropy`), the bound function of (3) and (6) is
--   $$F(s)=h\Big(\frac{1+\sqrt{(s/2)^2-1}}{2}\Big).$$
--   The Devetak–Winter rate (2), with Eve's information replaced by the bound (3), is $r_{DW}(Q,S)=1-h(Q)-F(S)$.
--
--   **Formalization Note** The square root is `Real.sqrt`, so for $|s|\le2$ it is $0$ and $F(s)=h(1/2)=1$, the trivial bound $\chi\le1$. The paper uses $F$ only for $s\ge2$; the extension to $s<2$ is disclosed in every statement that uses it. For $|s|\le2\sqrt2$ the argument of $h$ lies in $[1/2,1]$.
-- source:
--   Acín, Brunner, Gisin, Massar, Pironio, Scarani, Device-independent security of quantum cryptography against collective attacks, arXiv:quant-ph/0702152v2, p. 2, Eqs. (2), (3); p. 3, Eq. (6); p. 4, Fig. 1

import Mathlib
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy

namespace DIQKDCollective

/-!
# The bound function `F` and the Devetak–Winter rate

Acín et al., arXiv:quant-ph/0702152v2, p. 2 (Eqs. (2), (3)), p. 3 (Eq. (6)), p. 4 (Fig. 1).

* `h` is the binary entropy in bits, the published `WildeQIT.binaryEntropy`.
* `F(s) = h((1 + √((s/2)² − 1))/2)` (Eqs. (3), (6)). With `Real.sqrt`, `F(s) = h(1/2) = 1`
  whenever `|s| ≤ 2`, the value of the trivial bound `χ ≤ 1` there.
* `r_DW(Q, S) = I(A₀ : B₁) − χ(B₁ : E) = 1 − h(Q) − F(S)`, with `χ(B₁ : E)` replaced by the
  bound (3) (Eq. (2) and p. 4).
-/

/-- `F(s) = h((1 + √((s/2)² − 1))/2)`, with `h` the binary entropy in bits. For `|s| ≤ 2`,
`Real.sqrt` of the negative number is `0` and `F(s) = 1`. -/
noncomputable def Fbound (s : ℝ) : ℝ :=
  WildeQIT.binaryEntropy ((1 + Real.sqrt ((s / 2) ^ 2 - 1)) / 2)

/-- The device-independent Devetak–Winter rate with Eve's information given by the bound (3):
`r_DW(Q, S) = 1 − h(Q) − F(S)`. -/
noncomputable def rDW (Q S : ℝ) : ℝ :=
  1 - WildeQIT.binaryEntropy Q - Fbound S

end DIQKDCollective


