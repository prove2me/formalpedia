-- Prove2me | Definitions.hex_72.hex_a8.Def_RandRegSparse_Binomial
-- name    : RandRegSparse_Binomial
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T22:33:01.031014+00:00
-- url     : https://prove2.me/theorems/72a8aa4c-f5dd-5f2c-bce8-1fbdd9f849b8
-- title:
--   Binomial probabilities $P\{\mathrm{Bin}(m,p)=k\}$ and $P\{\mathrm{Bin}(m,p)\ge x\}$
-- statement:
--   $P\{\mathrm{Bin}(m,p)=k\}=\binom mk p^k(1-p)^{m-k}$ and $P\{\mathrm{Bin}(m,p)\ge x\}=\sum_{k\le m,\,k\ge x}\binom mk p^k(1-p)^{m-k}$. They are used in Theorem 3.1 and as the degree law $\mathrm{Bin}(d,p)$ of Lemma 4.9.
-- source:
--   Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network Designs, arXiv:2606.14995v2, Theorem 3.1, p. 9; Lemma 4.9, p. 22

import Mathlib

/-!
# Binomial probabilities

Li, Niu, Wei and Xu, *Optimality of Random Regular Graphs in Sparse Network Designs*,
arXiv:2606.14995v2: `Bin(m, p)` appears in Theorem 3.1 (p. 9) and as the degree law of
Lemma 4.9 (p. 22).

**Formalization Note.** `binomPmf m p k = C(m, k) p^k (1 − p)^{m−k}` (zero for `k > m` because
the binomial coefficient vanishes); `binomTail m p x = P{Bin(m, p) ≥ x}`.
-/

namespace RandRegSparse

/-- `P{Bin(m, p) = k}`. -/
noncomputable def binomPmf (m : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k)

/-- `P{Bin(m, p) ≥ x}`. -/
noncomputable def binomTail (m : ℕ) (p x : ℝ) : ℝ :=
  ∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => x ≤ (k : ℝ)), binomPmf m p k

end RandRegSparse


