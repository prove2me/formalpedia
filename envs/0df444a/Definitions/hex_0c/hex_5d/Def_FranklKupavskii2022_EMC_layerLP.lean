-- Prove2me | Definitions.hex_0c.hex_5d.Def_FranklKupavskii2022_EMC_layerLP
-- name    : FranklKupavskii2022_EMC_layerLP
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T20:54:04.514462+00:00
-- url     : https://prove2.me/theorems/0c5d55d8-cbbc-5a78-9615-37e49aee846e
-- title:
--   Layer counts and the dual bound of the layer linear program
-- statement:
--   Three auxiliary quantities for bounding the family $\mathcal F(\emptyset)$ in the proof of the Erdős Matching Conjecture in the range $n\ge \frac53 sk-\frac23 s$.
--
--   1. **Layer count.** For integers $m,s,k,i$,
--   $$U_i(m,s,k)=\binom{i(s+1)-1}{i+1}\binom{m+1-(i+1)(s+1)}{k-i-1}.$$
--   This is the bound (51) of the paper on the size of the layer $\mathcal G_i$ of an initial family $\mathcal G\subset\binom{[m]}{k}$: a member of $\mathcal G_i$ has exactly $i+1$ elements in $[i(s+1)-1]$, none in $[i(s+1),(i+1)(s+1)-1]$, and its remaining $k-i-1$ elements in $[(i+1)(s+1),m]$.
--
--   2. **Normalized layer term.** With $c_1=\frac{4997}{3000}$, $c_2=\frac53$ and $\rho=\frac{2001}{2000}$, for $K\ge 1$ and $i\ge 1$,
--   $$T(K,i)=\frac{i-3}{4i}\,\rho^{i+1}\,\frac{K(K-1)\cdots(K-i+1)\; i^{i+1}}{(i+1)!\;c_1^{\,i}\,K^{i}}\Bigl(1-\frac{i+1}{c_2K}\Bigr)^{K-i}.$$
--   Up to the perturbation factors $\rho^{i+1}$ and $c_1<c_2$, $\frac{4i}{i-3}T(K,i)$ is the asymptotic value, as $s\to\infty$ with $m\approx \frac53 sK$, of $U_i(m,s,K+1)/\bigl(s\binom{m}{K}\bigr)$ (compare $\varphi(k,i,c)$ in eq. (53) of the paper).
--
--   3. **Dual bound of the layer linear program.**
--   $$B(K)=\frac34\Bigl(1-\bigl(1-\tfrac{1}{c_1K}\bigr)^{K}\Bigr)+\sum_{i=4}^{K}T(K,i).$$
--   Here $1-(1-\frac1{c_1K})^K$ bounds $\bigl(\binom mK-\binom{m-s}K\bigr)/\binom mK$, the relative size of the extremal $K$-uniform family with matching number $s$, and the weights $\frac34$ and $\frac{i-3}{4i}=\max\{0,1-\frac34\cdot\frac{i+1}{i}\}$ come from the dual of the linear program over the layer sizes $|\mathcal G_i|$ constrained by Lemma 8 ($|\partial_{res}\mathcal G_i|\ge\frac{i+1}{is}|\mathcal G_i|$) and by (51).
--
--   **Formalization Note.** $K(K-1)\cdots(K-i+1)$ is `K.descFactorial i`; all quantities are real numbers except the natural-number count $U_i$.
-- source:
--   Frankl–Kupavskii, The Erdős Matching Conjecture and concentration inequalities, arXiv:1806.08855v3, Appendix §10.1, eq. (51) and (53); Lemma 8 (p. 5)

import Mathlib

namespace FranklKupavskii2022.EMC

/-- The counting bound for the `i`-th layer `G_i` of an initial family `G ⊂ \binom{[m]}{k}`
(Frankl–Kupavskii, arXiv:1806.08855v3, Appendix §10.1, eq. (51)): a member of `G_i` has exactly
`i + 1` elements in `[i(s + 1) − 1]`, none in `[i(s + 1), (i + 1)(s + 1) − 1]`, and its remaining
`k − i − 1` elements in `[(i + 1)(s + 1), m]`. -/
def layerBound (m s k i : ℕ) : ℕ :=
  (i * (s + 1) - 1).choose (i + 1) * (m + 1 - (i + 1) * (s + 1)).choose (k - i - 1)

/-- The normalized weighted layer term used to bound `|F(∅)|`: with `c₁ = 4997/3000`,
`c₂ = 5/3`, `ρ = 2001/2000`,
`lpTerm K i = \frac{i-3}{4i} ρ^{i+1} \frac{K^{\underline{i}}\, i^{i+1}}{(i+1)!\, c₁^i K^i}
  \Bigl(1 - \frac{i+1}{c₂ K}\Bigr)^{K-i}`. -/
noncomputable def lpTerm (K i : ℕ) : ℝ :=
  ((i : ℝ) - 3) / (4 * i) * (2001 / 2000 : ℝ) ^ (i + 1) *
    ((K.descFactorial i : ℝ) * (i : ℝ) ^ (i + 1) /
      (((i + 1).factorial : ℝ) * (4997 / 3000 : ℝ) ^ i * (K : ℝ) ^ i)) *
    (1 - ((i : ℝ) + 1) / (5 / 3 * (K : ℝ))) ^ (K - i)

/-- The value of the dual bound of the layer linear program:
`lpBound K = \frac34\bigl(1 - (1 - \frac{1}{c₁K})^K\bigr) + \sum_{i=4}^{K} lpTerm K i`. -/
noncomputable def lpBound (K : ℕ) : ℝ :=
  3 / 4 * (1 - (1 - 1 / (4997 / 3000 * (K : ℝ))) ^ K) + ∑ i ∈ Finset.Icc 4 K, lpTerm K i

end FranklKupavskii2022.EMC


