-- Prove2me | Definitions.hex_d3.hex_8f.Def_HamSimOptLB_SignDistribution
-- name    : HamSimOptLB_SignDistribution
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:40:44.836487+00:00
-- url     : https://prove2.me/theorems/d38f9955-4c57-5b88-ab6e-b344f970a6b4
-- title:
--   The hard sign distribution $P=(P_++P_-)/2$ of Eq. (D2)
-- statement:
--   For coefficients $a$, $\epsilon>0$ and $K^*$, let
--   $$\eta=\min\Big(\frac{16\sqrt\epsilon}{\lambda_{K^*}},\frac12\Big),\qquad \eta=\tfrac12\text{ when }\lambda_{K^*}=0.$$
--   $P_\pm$ are the product distributions on $\{\pm1\}^L$ with
--   $$P_\pm[s_j=+1]=\begin{cases}1/2,&j\le K^*,\\(1\pm\eta)/2,&j>K^*,\end{cases}\tag{D2}$$
--   ($1$-based $j$), and $P=(P_++P_-)/2$.
-- source:
--   A. Zlokapa, R. R. Allen, A. W. Harrow, Optimal Lower Bounds for Hamiltonian Simulation, arXiv:2607.19852v1, Eq. (D2), p. 17

import Mathlib
import Definitions.hex_71.hex_61.Def_HamSimOptLB_Basic

/-!
# The hard sign distribution `P` of Eq. (D2)

Zlokapa, Allen, Harrow, *Optimal Lower Bounds for Hamiltonian Simulation*, arXiv:2607.19852v1,
Eq. (D2), p. 17.

For `K*` and `ϵ > 0`: `η = min(16√ϵ/λ_{K*}, 1/2)`, with `η = 1/2` when `λ_{K*} = 0`. `P_±` are
product distributions on `{±1}^L` with `P_±[s_j = +1] = 1/2` for `j ≤ K*` and `(1 ± η)/2` for
`j > K*` (1-based `j`; 0-based `i < K*` and `i ≥ K*`), and `P = (P_+ + P_−)/2`.
-/

namespace HamSimOptLB

/-- The bias `η = min(16√ϵ/λ_K, 1/2)`, with `η = 1/2` when `λ_K = 0` (Eq. (D2)). -/
noncomputable def signBias {L : ℕ} (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) : ℝ :=
  if tailMass a K = 0 then 1 / 2 else min (16 * Real.sqrt ϵ / tailMass a K) (1 / 2)

/-- `P_ν[s_i = σ]` for `ν = ±1`: `1/2` for the head indices `i < K` (0-based) and
`(1 + νσ η)/2` for the tail indices, so `P_±[s_i = +1] = (1 ± η)/2`. -/
noncomputable def biasedSignProb {L : ℕ} (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (ν : ℤˣ) (i : Fin L)
    (σ : ℤˣ) : ℝ :=
  if i.val < K then 1 / 2 else (1 + (((ν * σ : ℤˣ) : ℤ) : ℝ) * signBias a ϵ K) / 2

/-- The distribution `P = (P_+ + P_−)/2` of Eq. (D2) on `{±1}^L`. -/
noncomputable def signDist {L : ℕ} (a : Fin L → ℝ) (ϵ : ℝ) (K : ℕ) (s : Fin L → ℤˣ) : ℝ :=
  ((∏ i, biasedSignProb a ϵ K 1 i (s i)) + ∏ i, biasedSignProb a ϵ K (-1) i (s i)) / 2

end HamSimOptLB


