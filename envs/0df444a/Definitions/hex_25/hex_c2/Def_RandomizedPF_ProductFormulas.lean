-- Prove2me | Definitions.hex_25.hex_c2.Def_RandomizedPF_ProductFormulas
-- name    : RandomizedPF_ProductFormulas
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:39.472121+00:00
-- url     : https://prove2.me/theorems/25c2b2c5-f76e-532c-a6c5-7f8d2db19924
-- title:
--   Product formulas $V(\lambda)$, $S_1$, $S_1^{\mathrm{rev}}$, permuted Suzuki formulas $S^\sigma_{2k}$, the $\kappa$-row formula (21), the average evolution (22) and the randomized channels
-- statement:
--   A *product formula* on $L$ summands is a finite list of factors $(c,j)$, $c\in\mathbb C$, $j\in\{1,\dots,L\}$; at $\lambda\in\mathbb C$ and matrices $H_1,\dots,H_L$ it is the ordered product of the matrix exponentials $\exp(c\lambda H_j)$ (first factor leftmost).
--
--   - $V(\lambda)=\exp(\lambda\sum_{j=1}^L H_j)$ (Eq. (2)).
--   - $S_1(\lambda)=\prod_{j=1}^{L}\exp(\lambda H_j)=e^{\lambda H_1}\cdots e^{\lambda H_L}$ and $S_1^{\mathrm{rev}}(\lambda)=\prod_{j=L}^{1}\exp(\lambda H_j)$ (Eq. (19)).
--   - $p_k=1/(4-4^{1/(2k-1)})$ (positive real root).
--   - For $\sigma\in\mathrm{Sym}(L)$: $S^\sigma_2(\lambda)=\prod_{j=1}^{L}\exp(\tfrac\lambda2H_{\sigma(j)})\prod_{j=L}^{1}\exp(\tfrac\lambda2H_{\sigma(j)})$ and, for $k\ge2$, $S^\sigma_{2k}(\lambda)=[S^\sigma_{2k-2}(p_k\lambda)]^2\,S^\sigma_{2k-2}((1-4p_k)\lambda)\,[S^\sigma_{2k-2}(p_k\lambda)]^2$ (Eqs. (6), (46)). $S(c\lambda)$ multiplies every weight by $c$. The index $k=0$ is the empty product (unused).
--   - For real $q_1,\dots,q_\kappa$ and $\pi_1,\dots,\pi_\kappa\in\mathrm{Sym}(L)$, the $\kappa$-row formula relabelled by $\sigma$ has rows $i=1,\dots,\kappa$, row $i$ being $\exp(q_i\lambda H_{\sigma(\pi_i(1))})\cdots\exp(q_i\lambda H_{\sigma(\pi_i(L))})$; $\sigma=\mathrm{id}$ is (21).
--   - The average evolution of a permutation-indexed family is the operator $\frac1{L!}\sum_{\sigma\in\mathrm{Sym}(L)}F_\sigma(\lambda)$ (Eq. (22); also $\frac1{L!}\sum_\sigma S^\sigma_{2k}(\lambda)$).
--   - The randomized first-order channel is $\tfrac12(\operatorname{Ad}S_1(\lambda)+\operatorname{Ad}S_1^{\mathrm{rev}}(\lambda))$ (Eq. (15)), and the randomized $(2k)$th-order channel is $\frac1{L!}\sum_\sigma\operatorname{Ad}S^\sigma_{2k}(\lambda)$ (Eq. (47)).
-- source:
--   A. M. Childs, A. Ostrander, Y. Su, Faster quantum simulation by randomization, arXiv:1805.08385v2, Eqs. (1)-(3), (6) pp. 1-3; (15), (19) pp. 5-6; (21)-(22) pp. 6-7; (46)-(47) p. 11

import Mathlib
import Definitions.hex_dd.hex_79.Def_RandomizedPF_Operators

set_option autoImplicit false

/-!
# Product formulas: V(λ), S₁, S₁ʳᵉᵛ, the permuted Suzuki formulas S^σ_{2k}, the κ-row formula
# (21), the average evolution (22), and the randomized channels

Childs, Ostrander, Su, arXiv:1805.08385v2, Eqs. (1)–(3), (6), (19), (21), (22), (46);
channels p. 3, (15), (20), (47).

A *formula* is a list of factors `(c, j)`; at `λ ∈ ℂ` the factor `(c, j)` is the matrix
exponential `exp(c λ H_j)`, and the formula is the ordered product of its factors **in list
order** (first factor leftmost). Products of matrices are `List.prod`, never a commutative
`Finset.prod`.

* `idealEvolution H λ = V(λ) = exp(λ ∑_j H_j)` (Eq. (2)).
* `firstOrder L` is `S₁(λ) = ∏_{j=1}^{L} exp(λ H_j)` and `firstOrderRev L` is
  `S₁ʳᵉᵛ(λ) = ∏_{j=L}^{1} exp(λ H_j)` (Eq. (19)).
* `suzukiP k = p_k = 1/(4 − 4^{1/(2k−1)})` (real power, positive root).
* `suzuki σ k` is `S^σ_{2k}` of Eqs. (6)/(46): `S^σ_2(λ) = ∏_{j=1}^{L} exp((λ/2) H_{σ(j)}) ·
  ∏_{j=L}^{1} exp((λ/2) H_{σ(j)})` and `S^σ_{2k}(λ) = [S^σ_{2k−2}(p_kλ)]² S^σ_{2k−2}((1−4p_k)λ)
  [S^σ_{2k−2}(p_kλ)]²` for `k ≥ 2`. `S^σ_{2k−2}(cλ)` is the formula with every weight multiplied
  by `c` (`scale`). The index `k = 0` (not used by the paper) is the empty product `I`.
* `rows q π σ` is the κ-row formula (21) with the summands relabelled by `σ`: row `i` is
  `exp(q_i λ H_{σ(π_i(1))}) ⋯ exp(q_i λ H_{σ(π_i(L))})`, rows in order `i = 1, …, κ`; `σ = id`
  gives (21) and the average over `σ` is (22).
* `avgOperator H F λ = (1/L!) ∑_{σ ∈ Sym(L)} F_σ(λ)` (the average evolution, Eq. (22); an operator).
* `firstOrderChannel H λ = ½(Ad S₁(λ) + Ad S₁ʳᵉᵛ(λ))` (Eq. (15)) and
  `suzukiChannel H k λ = (1/L!) ∑_σ Ad S^σ_{2k}(λ)` (Eq. (47)): the random-unitary channels.
-/

noncomputable section

open scoped Matrix Nat

namespace RandomizedPF

variable {n : Type} [Fintype n] [DecidableEq n]

/-- A product formula on `L` summands: the factor `(c, j)` stands for `exp(c λ H_j)`; the formula
is the product of its factors in list order (first factor leftmost). -/
abbrev Formula (L : ℕ) := List (ℂ × Fin L)

/-- The matrix of a formula at `λ`: `∏ exp(c λ H_j)` over the factors `(c, j)` in list order. -/
def evalFormula {L : ℕ} (H : Fin L → Matrix n n ℂ) (F : Formula L) (lam : ℂ) : Matrix n n ℂ :=
  (F.map fun f => NormedSpace.exp ((f.1 * lam) • H f.2)).prod

/-- The ideal evolution `V(λ) = exp(λ ∑_{j=1}^{L} H_j)` (Eq. (2)). -/
def idealEvolution {L : ℕ} (H : Fin L → Matrix n n ℂ) (lam : ℂ) : Matrix n n ℂ :=
  NormedSpace.exp (lam • ∑ j, H j)

/-- `S₁(λ) = exp(λ H_1) exp(λ H_2) ⋯ exp(λ H_L)` (Eqs. (1), (19)). -/
def firstOrder (L : ℕ) : Formula L :=
  (List.finRange L).map fun j => ((1 : ℂ), j)

/-- `S₁ʳᵉᵛ(λ) = exp(λ H_L) ⋯ exp(λ H_1)` (Eqs. (12), (19)). -/
def firstOrderRev (L : ℕ) : Formula L :=
  (List.finRange L).reverse.map fun j => ((1 : ℂ), j)

/-- `S(cλ)` for a formula `S`: every weight multiplied by `c`. -/
def scale {L : ℕ} (c : ℂ) (F : Formula L) : Formula L :=
  F.map fun f => (c * f.1, f.2)

/-- Suzuki's parameter `p_k = 1/(4 − 4^{1/(2k−1)})` (Eqs. (3), (46); used for `k ≥ 2`). -/
def suzukiP (k : ℕ) : ℝ :=
  1 / (4 - (4 : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ) - 1)))

/-- The permuted `(2k)`th-order Suzuki formula `S^σ_{2k}` (Eqs. (6), (46)):
`S^σ_2(λ) = ∏_{j=1}^{L} exp((λ/2) H_{σ(j)}) ∏_{j=L}^{1} exp((λ/2) H_{σ(j)})`,
`S^σ_{2k}(λ) = [S^σ_{2k−2}(p_kλ)]² S^σ_{2k−2}((1 − 4p_k)λ) [S^σ_{2k−2}(p_kλ)]²` for `k ≥ 2`.
The case `k = 0` is the empty product (not used). -/
def suzuki {L : ℕ} (σ : Equiv.Perm (Fin L)) : ℕ → Formula L
  | 0 => []
  | 1 => (List.finRange L).map (fun j => ((1 / 2 : ℂ), σ j)) ++
      (List.finRange L).reverse.map (fun j => ((1 / 2 : ℂ), σ j))
  | (k + 2) =>
      scale (suzukiP (k + 2) : ℂ) (suzuki σ (k + 1)) ++ scale (suzukiP (k + 2) : ℂ) (suzuki σ (k + 1)) ++
        scale (1 - 4 * (suzukiP (k + 2) : ℂ)) (suzuki σ (k + 1)) ++
        scale (suzukiP (k + 2) : ℂ) (suzuki σ (k + 1)) ++ scale (suzukiP (k + 2) : ℂ) (suzuki σ (k + 1))

/-- The κ-row formula (21) with summands relabelled by `σ`: rows `i = 1, …, κ` in order, row `i`
being `exp(q_i λ H_{σ(π_i(1))}) ⋯ exp(q_i λ H_{σ(π_i(L))})`. `σ = 1` gives (21); averaging over
`σ` gives (22). -/
def rows {L κ : ℕ} (q : Fin κ → ℝ) (π : Fin κ → Equiv.Perm (Fin L)) (σ : Equiv.Perm (Fin L)) :
    Formula L :=
  (List.finRange κ).flatMap fun i => (List.finRange L).map fun l => ((q i : ℂ), σ (π i l))

/-- The average evolution operator `(1/L!) ∑_{σ ∈ Sym(L)} F_σ(λ)` of a permutation-indexed family
of formulas (Eq. (22) for `F = rows q π`; `(1/L!) ∑_σ S^σ_{2k}(λ)` for `F σ = suzuki σ k`). -/
def avgOperator {L : ℕ} (H : Fin L → Matrix n n ℂ) (F : Equiv.Perm (Fin L) → Formula L) (lam : ℂ) :
    Matrix n n ℂ :=
  ((L ! : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin L), evalFormula H (F σ) lam

/-- The randomized first-order channel `½(Ad S₁(λ) + Ad S₁ʳᵉᵛ(λ))` (Eq. (15), Theorem 1). -/
def firstOrderChannel {L : ℕ} (H : Fin L → Matrix n n ℂ) (lam : ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  (1 / 2 : ℂ) • (unitaryChannel (evalFormula H (firstOrder L) lam) +
    unitaryChannel (evalFormula H (firstOrderRev L) lam))

/-- The randomized `(2k)`th-order channel `(1/L!) ∑_{σ ∈ Sym(L)} Ad S^σ_{2k}(λ)` (Eq. (47)): apply
`S^σ_{2k}(λ)` for a uniformly random permutation `σ`. -/
def suzukiChannel {L : ℕ} (H : Fin L → Matrix n n ℂ) (k : ℕ) (lam : ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  ((L ! : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin L), unitaryChannel (evalFormula H (suzuki σ k) lam)

end RandomizedPF


