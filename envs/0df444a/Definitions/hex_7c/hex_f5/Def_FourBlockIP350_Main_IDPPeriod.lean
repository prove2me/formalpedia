-- Prove2me | Definitions.hex_7c.hex_f5.Def_FourBlockIP350_Main_IDPPeriod
-- name    : FourBlockIP350_Main_IDPPeriod
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:05:33.299043+00:00
-- url     : https://prove2.me/theorems/7cf5938a-d439-58fb-8197-71769785f898
-- title:
--   Explicit uniform IDP dilation factor (k,\bar\Delta)$
-- statement:
--   An explicit choice of the uniform integer-decomposition dilation factor for generalized $n$-fold matrices.
--
--   For integers $k\ge 1$ (block dimension) and $\bar\Delta\ge 1$ (bound on the absolute values of the entries of the blocks $B^{(i)},D^{(i)}$), let $\operatorname{lcm}[1..K]$ denote the least common multiple of $1,2,\dots,K$ and put
--
--   $$
--   U=(4k\bar\Delta+1)^{2k},\qquad K_1=\bigl(2(4k+1)U+1\bigr)^{k},\qquad K_2=\bigl(2(4k+1)\bar\Delta+1\bigr)^{k}.
--   $$
--
--   The dilation factor is
--
--   $$
--   N(k,\bar\Delta)=K_1\cdot\operatorname{lcm}[1..K_1]\cdot K_2\cdot\operatorname{lcm}[1..K_2].
--   $$
--
--   Here $U$ bounds the entries of Graver elements of a single brick $\begin{pmatrix}B^{(i)}&I\\ D^{(i)}&0\end{pmatrix}$, and the factors $K\cdot\operatorname{lcm}[1..K]$ arise from the balancing (Steinitz-type) arguments in the proof of Ligthart's uniform IDP dilation (Corollary 12). This number is the integer $N$ of Proposition 2.6: for every generalized $n$-fold matrix $Q$ with $k\times k$ blocks and entries bounded by $\bar\Delta$, and every integral $w$, the polyhedron $\{z\ge 0: Qz=Nw\}$ has the integer decomposition property.
--
--   **Formalization Note** `idpPeriod k Δ` is a plain computable natural-number function; `idpLcm K` is the `Finset.lcm` of the identity over `Finset.Icc 1 K`.
-- source:
--   Jansen–Ohnesorge–Wambsganz, A Fixed-Parameter Algorithm for 4-Block Integer Programming (STOC 2027 submission #350), Proposition 2.6, p. 5; explicit constants from Ligthart (2026), Corollary 12 (Lemmas 8, 9)

import Mathlib

namespace FourBlockIP350.Main

/-- The least common multiple of `1, 2, …, K` (equal to `1` for `K = 0`). -/
def idpLcm (K : ℕ) : ℕ := (Finset.Icc 1 K).lcm id

/-- An explicit uniform IDP dilation factor for generalized `n`-fold matrices with `k × k`
blocks and entries bounded by `Δ` (Ligthart, Corollary 12, with explicit constants):
with `U = (4kΔ+1)^(2k)`, `K₁ = (2(4k+1)U+1)^k`, `K₂ = (2(4k+1)Δ+1)^k`, the factor is
`K₁·lcm(1..K₁) · K₂·lcm(1..K₂)`. -/
def idpPeriod (k Δ : ℕ) : ℕ :=
  let U := (2 * (k + k) * Δ + 1) ^ (k + k)
  let K1 := (2 * (4 * k + 1) * U + 1) ^ k
  let K2 := (2 * (4 * k + 1) * Δ + 1) ^ k
  (K1 * idpLcm K1) * ((K2 * idpLcm K2) * 1)

end FourBlockIP350.Main


