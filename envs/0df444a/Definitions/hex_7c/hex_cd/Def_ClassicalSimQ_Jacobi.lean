-- Prove2me | Definitions.hex_7c.hex_cd.Def_ClassicalSimQ_Jacobi
-- name    : ClassicalSimQ_Jacobi
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:55.648338+00:00
-- url     : https://prove2.me/theorems/7ccdea17-6c89-53c2-bfa5-e675b19f6cfc
-- title:
--   Jacobi polynomials $P_\ell^{(\alpha,\beta)}$ and the multiplier $\phi_\ell(t)$
-- statement:
--   The **Jacobi polynomial** in the standard normalisation is
--   $$
--   P_\ell^{(\alpha,\beta)}(s)=\sum_{k=0}^{\ell}\binom{\ell+\alpha}{\ell-k}\binom{\ell+\beta}{k}\Big(\frac{s-1}{2}\Big)^k\Big(\frac{s+1}{2}\Big)^{\ell-k},
--   $$
--   so that $P_\ell^{(\alpha,\beta)}(1)=\binom{\ell+\alpha}{\ell}$ and $P_\ell^{(\alpha,\beta)}(-1)=(-1)^\ell\binom{\ell+\beta}{\ell}$. The multiplier of Proposition B.3 is
--   $$
--   \phi_\ell(t)=\frac{P_\ell^{(2,0)}(2t-1)}{P_\ell^{(2,0)}(1)}.
--   $$
--
--   For example $P_1^{(2,0)}(s)=2s+1$, so $\phi_1(t)=(4t-1)/3$.
--
--   **Formalization Note** The parameters $\alpha,\beta$ are natural numbers; only $(2,0)$ is used. The denominator $P_\ell^{(2,0)}(1)=\binom{\ell+2}{2}$ is positive.
-- source:
--   de Gois, Santos & Vieira, Quantum communication and Bell nonlocality require infinite classical communication to simulate, arXiv:2609.04182v1, Proposition B.3, p. 22, Eq. (124); Eq. (136), p. 23

import Mathlib

namespace ClassicalSimQ

/-- The **Jacobi polynomial** `P_ℓ^{(α,β)}` in the standard normalisation
(de Gois, Santos and Vieira, arXiv:2609.04182v1, Proposition B.3, p. 22, and Eq. (136), p. 23):
`P_ℓ^{(α,β)}(s) = ∑_{k=0}^{ℓ} C(ℓ+α, ℓ−k) C(ℓ+β, k) ((s−1)/2)^k ((s+1)/2)^{ℓ−k}`,
so that `P_ℓ^{(α,β)}(1) = C(ℓ+α, ℓ)` and `P_ℓ^{(α,β)}(−1) = (−1)^ℓ C(ℓ+β, ℓ)`.

**Formalization Note.** The parameters `α, β` are natural numbers (the mission uses `(2, 0)`);
for natural parameters the binomial coefficients are the usual ones. -/
noncomputable def jacobiP (ℓ α β : ℕ) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (ℓ + 1),
    (Nat.choose (ℓ + α) (ℓ - k) : ℝ) * (Nat.choose (ℓ + β) k : ℝ) *
      ((s - 1) / 2) ^ k * ((s + 1) / 2) ^ (ℓ - k)

/-- The multiplier `ϕ_ℓ(t) = P_ℓ^{(2,0)}(2t − 1) / P_ℓ^{(2,0)}(1)` (Eq. (124)). The denominator is
`C(ℓ+2, ℓ) > 0`. -/
noncomputable def phiMult (ℓ : ℕ) (t : ℝ) : ℝ :=
  jacobiP ℓ 2 0 (2 * t - 1) / jacobiP ℓ 2 0 1

end ClassicalSimQ


