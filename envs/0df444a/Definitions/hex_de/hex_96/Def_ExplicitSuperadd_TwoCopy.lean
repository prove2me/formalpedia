-- Prove2me | Definitions.hex_de.hex_96.Def_ExplicitSuperadd_TwoCopy
-- name    : ExplicitSuperadd_TwoCopy
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:53.199499+00:00
-- url     : https://prove2.me/theorems/de962170-0535-5f5e-ad1d-0040f9847569
-- title:
--   $s=\gamma^2/(1+\varepsilon)^2$, the entropy $H(\rho_{k,\gamma,\varepsilon})$ of the spectrum (31), $d_k(s)$ (21) and $D_M(s)$
-- statement:
--   - $s=\gamma^2/(1+\varepsilon)^2$ (Eq. (11)).
--   - $H(\rho_{k,\gamma,\varepsilon})=-\sum\lambda\log\lambda$ for a density matrix with eigenvalues $\frac{1+s(k-1)}{k^2}$ (once), $\frac{1-s}{k^2}$ ($k-1$ times) and $\frac1{k^2}$ ($k(k-1)$ times) (Eq. (31)), with $0\log0=0$.
--   - $d_k(s)=\frac{[1+(k-1)s]\log[1+(k-1)s]}{k^2}+\frac{(k-1)(1-s)\log(1-s)}{k^2}$ (Eq. (21)).
--   - $D_M(s)=2\log M-H(\rho_{M,\gamma,\varepsilon})$ (Corollary 2).
--
--   **Formalization Note** The paper uses $\rho_{k,\gamma,\varepsilon}$ only through its entropy, which depends only on the spectrum (31); it is defined as $-\sum\lambda\log\lambda$ over that list (`Real.negMulLog`). Natural logarithms.
-- source:
--   H.-C. Cheng, B. Lovitz and P. Wu, arXiv:2609.26743v2, Eqs. (11)-(12), (21), pp. 3-4 (PDF 3-4); Supplement Eq. (31), p. 2 (PDF 7), Corollary 2, p. 5 (PDF 10)

import Mathlib

/-!
# Two-copy quantities: `s`, `H(ρ_{k,γ,ε})`, `d_k(s)` and `D_M(s)`

H.-C. Cheng, B. Lovitz and P. Wu, arXiv:2609.26743v2: Eqs. (11)-(12), (21) (pp. 3-4);
Supplement Eq. (31) (p. 2) and Corollary 2 (p. 5). Natural logarithms.
-/

noncomputable section

namespace ExplicitSuperadd

/-- `s = γ² / (1 + ε)²` (Eq. (11)). -/
def sPar (γ ε : ℝ) : ℝ := γ ^ 2 / (1 + ε) ^ 2

/-- The entropy `H(ρ_{k,γ,ε}) = −∑ λ log λ` of a density matrix with eigenvalues
`(1 + s(k−1))/k²` (once), `(1 − s)/k²` (`k − 1` times) and `1/k²` (`k(k−1)` times) (Eq. (31)),
with `0 log 0 = 0` (`Real.negMulLog x = −x log x`). -/
def entRho (k : ℕ) (s : ℝ) : ℝ :=
  Real.negMulLog ((1 + s * ((k : ℝ) - 1)) / (k : ℝ) ^ 2) +
    ((k : ℝ) - 1) * Real.negMulLog ((1 - s) / (k : ℝ) ^ 2) +
    ((k : ℝ) * ((k : ℝ) - 1)) * Real.negMulLog (1 / (k : ℝ) ^ 2)

/-- `d_k(s) = ([1 + (k−1)s] log[1 + (k−1)s] + (k−1)(1−s) log(1−s)) / k²` (Eq. (21)). -/
def dk (k : ℕ) (s : ℝ) : ℝ :=
  (1 + ((k : ℝ) - 1) * s) * Real.log (1 + ((k : ℝ) - 1) * s) / (k : ℝ) ^ 2 +
    ((k : ℝ) - 1) * (1 - s) * Real.log (1 - s) / (k : ℝ) ^ 2

/-- `D_M(s) = 2 log M − H(ρ_{M,γ,ε})` (Corollary 2), with `s = γ²/(1+ε)²`. -/
def DM (M : ℕ) (s : ℝ) : ℝ := 2 * Real.log M - entRho M s

end ExplicitSuperadd


