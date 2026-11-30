-- Prove2me | Definitions.hex_82.hex_92.Def_STOC2027BoolCSP_Approximation_Sampler
-- name    : STOC2027BoolCSP_Approximation_Sampler
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T16:54:34.829033+00:00
-- url     : https://prove2.me/theorems/82925e8a-ea32-442b-98a4-4093300ab0d8
-- title:
--   The certified bisection sampler $\widetilde Z_b$ of Lemma 7.3
-- statement:
--   The explicit finite Gaussian sampler of Lemma 7.3: certified bisection for the normal quantile with a certified Taylor evaluation of the normal distribution function.
--
--   Fix $b\ge2$ and $h=2^{-b}$. Read $b$ unbiased bits $s_0,\dots,s_{b-1}$ as the integer $J=\sum_i s_i2^i\in\{0,\dots,2^b-1\}$ and target the midpoint probability $p=(J+\tfrac12)h$. Let
--   $$T=2\bigl(\lfloor\sqrt{b+1}\rfloor+1\bigr),\qquad C=T^2,\qquad L=2C^2+2C+T+b+4,$$
--   and let
--   $$S_L(x)=\sum_{j=0}^{L}\frac{(-1)^jx^{2j+1}}{2^j\,j!\,(2j+1)}$$
--   be the truncated Taylor series of $S(x)=\int_0^xe^{-t^2/2}\,dt$, so that $\Phi(x)=\tfrac12+S(x)/\sqrt{2\pi}$. The test "$\Phi(x)\ge p$" is carried out exactly in $\mathbb Q$ as
--   $$S_L(x)\ \ge\ (2p-1)\,S_L(T),$$
--   where $S_L(T)$ replaces the constant $S(\infty)=\sqrt{\pi/2}$. Starting from the bracket $[-T,T]$, $2b+3$ bisection steps keep the upper half when the test holds at the midpoint and the lower half otherwise. The output $\widetilde Z_b$ is the upper end of the final bracket, a dyadic rational.
--
--   This is the sampler whose law is coupled to $N(0,1)$ in Lemma 7.3; every quantity is a fixed polynomial in $b$, and the computation uses only integer additions, multiplications and comparisons.
--
--   **Formalization Note** `seedIndex`, `radius` ($T$), `terms` ($L$), `steps` ($2b+3$), `taylorS` ($S_L$), `test`, `bisect`, `sampleJ b J` (output for cell $J$) and `sampleOut b s` are all computable. Instead of approximating $1/\sqrt{2\pi}$ via Machin's formula as in the source, the comparison normalizes by $S_L(T)$; this avoids $\pi$ while keeping the source's certified-CDF-plus-bisection design.
-- source:
--   Zheng, He, Xie, Approximation and Even Arity Hardness for Boolean Constraint Satisfaction, STOC 2027 submission #40, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/40.pdf, Section 7.3, Lemma 7.3 and its proof, printed pp. 15-16

import Mathlib

namespace STOC2027BoolCSP.Approximation.Sampler

/-- The integer `J ∈ {0, …, 2^b − 1}` read from `b` unbiased bits, least significant bit first
(bit `i` has weight `2^i`). -/
def seedIndex {b : ℕ} (s : Fin b → Bool) : ℕ :=
  ∑ i : Fin b, if s i then 2 ^ (i : ℕ) else 0

/-- The bisection radius `T = 2(⌊√(b+1)⌋ + 1) ≥ 2⌈√(b+1)⌉` of Section 7.3. -/
def radius (b : ℕ) : ℕ := 2 * (Nat.sqrt (b + 1) + 1)

/-- The number of Taylor terms used for the certified evaluation of the normal integral:
`L = 2C² + 2C + T + b + 4` with `C = T²`, a fixed polynomial in `b`. -/
def terms (b : ℕ) : ℕ :=
  2 * (radius b * radius b) * (radius b * radius b) + 2 * (radius b * radius b) + radius b + b + 4

/-- The number of bisection steps, `2b + 3`. -/
def steps (b : ℕ) : ℕ := 2 * b + 3

/-- The truncated Taylor series of `S(x) = ∫₀ˣ e^{-t²/2} dt`:
`S_L(x) = Σ_{j=0}^{L} (-1)^j x^{2j+1} / (2^j j! (2j+1))`, evaluated exactly in `ℚ`. Since
`Φ(x) = 1/2 + S(x)/√(2π)`, this is the Taylor series of the paper's certified CDF evaluation. -/
def taylorS (L : ℕ) (x : ℚ) : ℚ :=
  ∑ j ∈ Finset.range (L + 1),
    (-1) ^ j * x ^ (2 * j + 1) / (2 ^ j * (j.factorial : ℚ) * (2 * j + 1))

/-- The certified comparison `Φ(x) ≥ p` at the target `p = (J + 1/2) 2^{-b}`, carried out as
`S_L(x) ≥ (2p − 1) S_L(T)`: the normalizing constant `S(∞) = √(π/2)` is replaced by `S_L(T)`. -/
def test (b J : ℕ) (x : ℚ) : Bool :=
  decide (((2 * (J : ℚ) + 1) / 2 ^ b - 1) * taylorS (terms b) (radius b) ≤ taylorS (terms b) x)

/-- Bisection on `[-T, T]`: after `n` steps, the current bracket `(lo, hi)`. -/
def bisect (b J : ℕ) : ℕ → ℚ × ℚ
  | 0 => (-(radius b : ℚ), (radius b : ℚ))
  | n + 1 =>
    let p := bisect b J n
    if test b J ((p.1 + p.2) / 2) then (p.1, (p.1 + p.2) / 2) else ((p.1 + p.2) / 2, p.2)

/-- The sample for cell index `J`: the upper end of the bisection bracket after `2b + 3` steps,
a dyadic rational approximating the quantile `Φ^{-1}((J + 1/2) 2^{-b})`. -/
def sampleJ (b J : ℕ) : ℚ := (bisect b J (steps b)).2

/-- The sampler of Lemma 7.3: `Z̃_b` as a function of the `b` random bits. -/
def sampleOut (b : ℕ) (s : Fin b → Bool) : ℚ := sampleJ b (seedIndex s)

end STOC2027BoolCSP.Approximation.Sampler


