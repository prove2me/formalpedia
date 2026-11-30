-- Prove2me | Definitions.hex_09.hex_ea.Def_STOC2027BoolCSP_Approximation_ScoreFactor
-- name    : STOC2027BoolCSP_Approximation_ScoreFactor
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T16:53:43.596435+00:00
-- url     : https://prove2.me/theorems/09ea5ffd-1eab-4204-a844-0fc364df5f5e
-- title:
--   The explicit rational score factor $\tilde A=s\,P_L$ of Lemma 7.2
-- statement:
--   The explicit rational score factor of Lemma 7.2 and its ingredients.
--
--   Fix $m=k+1$. Given a rational $N\times N$ matrix $B$ and a rational accuracy $0<\mu\le1$, put
--   $$K=\Bigl\lceil\log_2\frac{16N}{\mu}\Bigr\rceil+1,\qquad L=3N\Bigl\lceil\log_2\frac{12N^2}{\mu}\Bigr\rceil .$$
--
--   1. **Approximation of $\pi$.** With $S_n(x)=\sum_{i<n}(-1)^i\frac{x^{2i+1}}{2i+1}$ the partial sums of the arctangent series, $p=16S_K(1/5)-4S_K(1/239)$ (Machin's identity $\pi=16\arctan\frac15-4\arctan\frac1{239}$).
--   2. **The shifted matrix.** $\delta'=p/m$, $H'=\delta'B+(1-\delta')I_N$ and $X=I_N-H'/N$.
--   3. **Binomial coefficients.** $c_j=\binom{2j}{j}\big/\bigl(4^j(2j-1)\bigr)$, so that $\sqrt{1-x}=1-\sum_{j\ge1}c_jx^j$ for $|x|<1$, and $P_L=I_N-\sum_{j=1}^{L}c_jX^j$.
--   4. **Approximation of $\sqrt N$.** $s=\lfloor 2^K\sqrt N\rfloor/2^K$, computed as an integer square root of $N4^K$.
--
--   The score factor is
--   $$\tilde A=s\,P_L .$$
--   Every step is exact rational arithmetic on numbers of bit length polynomial in the bit length of $B$, $N$ and $\log(1/\mu)$.
--
--   This is the construction in the proof of Lemma 7.2 ($H^{1/2}\approx\sqrt N\,P_L$ with $H'$ in place of $H=\delta B+(1-\delta)I_N$, $\delta=\pi/m$). The only change from the source is the concrete choice of the precisions: the number of Machin terms and the dyadic approximation of $\sqrt N$ are fixed by $K$.
--
--   **Formalization Note** `machinPi`, `sqrtCoeff`, `ceilLog2`, `sfPrec`, `sfDegree`, `sfX` and `scoreFactor` implement items 1–4 over `ℚ` and are computable; `ceilLog2 r` is `(Int.clog 2 r).toNat`.
-- source:
--   Zheng, He, Xie, Approximation and Even Arity Hardness for Boolean Constraint Satisfaction, STOC 2027 submission #40, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/40.pdf, Section 7.2, Lemma 7.2 and its proof, printed pp. 14-15

import Mathlib
import Definitions.hex_e1.hex_38.Def_STOC2027BoolCSP_Approximation_SDP

namespace STOC2027BoolCSP.Approximation

/-- Partial sum `Σ_{i<n} (-1)^i x^{2i+1}/(2i+1)` of the arctangent series. -/
def arctanPartial (x : ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, (-1 : ℚ) ^ i * x ^ (2 * i + 1) / (2 * i + 1)

/-- Machin's rational approximation `16 S_n(1/5) − 4 S_n(1/239)` of `π`
(`π = 16 arctan(1/5) − 4 arctan(1/239)`), with `n` terms of each arctangent series. -/
def machinPi (n : ℕ) : ℚ := 16 * arctanPartial (1 / 5) n - 4 * arctanPartial (1 / 239) n

/-- The coefficient `c_j = binom(2j, j) / (4^j (2j − 1))` of `√(1 − x) = 1 − Σ_{j≥1} c_j x^j`. -/
def sqrtCoeff (j : ℕ) : ℚ := (Nat.choose (2 * j) j : ℚ) / (4 ^ j * (2 * (j : ℚ) - 1))

/-- `⌈log₂ r⌉` (as a natural number, `0` when `r ≤ 1`). -/
def ceilLog2 (r : ℚ) : ℕ := (Int.clog 2 r).toNat

/-- The precision index `K = ⌈log₂(16N/μ)⌉ + 1` used for `π` (Machin terms) and for `√N`. -/
def sfPrec (N : ℕ) (μ : ℚ) : ℕ := ceilLog2 (16 * N / μ) + 1

/-- The truncation degree `L = 3N ⌈log₂(12N²/μ)⌉` of the binomial series. -/
def sfDegree (N : ℕ) (μ : ℚ) : ℕ := 3 * N * ceilLog2 (12 * N ^ 2 / μ)

/-- `X = I_N − H'/N` with `H' = δ'B + (1 − δ')I_N`, `δ' = p/m`, `m = k + 1`, `p = machinPi K`. -/
def sfX (k N : ℕ) (B : Matrix (Fin N) (Fin N) ℚ) (μ : ℚ) : Matrix (Fin N) (Fin N) ℚ :=
  1 - (1 / (N : ℚ)) •
    ((machinPi (sfPrec N μ) / ((k : ℚ) + 1)) • B +
      (1 - machinPi (sfPrec N μ) / ((k : ℚ) + 1)) • (1 : Matrix (Fin N) (Fin N) ℚ))

/-- The rational score factor of Lemma 7.2 (printed p. 14): `s · P_L` with
`P_L = I − Σ_{j=1}^{L} c_j X^j`, `L = sfDegree N μ`, and `s = ⌊2^K √N⌋ / 2^K` the dyadic lower
approximation of `√N` (`K = sfPrec N μ`). All arithmetic is exact rational arithmetic. -/
def scoreFactor (k N : ℕ) (B : Matrix (Fin N) (Fin N) ℚ) (μ : ℚ) : Matrix (Fin N) (Fin N) ℚ :=
  ((Nat.sqrt (N * 4 ^ sfPrec N μ) : ℚ) / 2 ^ sfPrec N μ) •
    (1 - ∑ j ∈ Finset.Icc 1 (sfDegree N μ), sqrtCoeff j • sfX k N B μ ^ j)

end STOC2027BoolCSP.Approximation


