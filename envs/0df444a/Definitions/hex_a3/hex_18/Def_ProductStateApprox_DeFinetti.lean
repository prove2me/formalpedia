-- Prove2me | Definitions.hex_a3.hex_18.Def_ProductStateApprox_DeFinetti
-- name    : ProductStateApprox_DeFinetti
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:52:14.573487+00:00
-- url     : https://prove2.me/theorems/a31835fb-eb56-5b59-b5fd-610a69116351
-- title:
--   Random disjoint ordered tuples and the errors of the de Finetti theorems without symmetry; the distortion bound of Lemma 16
-- statement:
--   Quantities of Section 2.3.
--
--   * "Random disjoint ordered subsets" $\vec i=(i_1,\dots,i_k)$, $\vec j=(j_1,\dots,j_m)$ of $[n]$: the pair $(\vec i,\vec j)$ is uniform over the pairs of tuples of distinct indices with disjoint ranges.
--   * Theorem 15: $p^{X_{\vec j}}(\vec x)=\Pr[X_{\vec j}=\vec x]$, the conditional marginal $p^{X_{\vec i}}_{X_{\vec j}=\vec x}$ and the conditional single-site laws $p^{X_a}_{X_{\vec j}=\vec x}$. The **classical error** is the left side of (16),
--   $$\mathbb E_{\vec j,\vec x}\mathbb E_{\vec i}\big\|p^{X_{\vec i}}_{X_{\vec j}=\vec x}-p^{X_{i_1}}_{X_{\vec j}=\vec x}\otimes\dots\otimes p^{X_{i_k}}_{X_{\vec j}=\vec x}\big\|_1^2,$$
--   with $\vec x\sim p^{X_{\vec j}}$ and $\|\cdot\|_1$ the $\ell_1$ distance on $\Sigma^k$.
--   * The **distortion bound** (19) of a measurement $\{M_x\}$ on $\mathbb C^d$: for every positive integer $k$ and every traceless Hermitian $\xi$ on $(\mathbb C^d)^{\otimes k}$, $(18d)^{-k/2}\|\xi\|_1\le\|\Lambda^{\otimes k}(\xi)\|_1$.
--   * Theorem 17: with $\vec x$ the outcomes of $\Lambda^{\otimes m}$ on $Q_{\vec j}$ (probability $\operatorname{tr}(E\rho)$) and $\rho_{\vec j,\vec x}$ the post-measurement state, the **quantum error** is the left side of (20),
--   $$\mathbb E_{\vec j,\vec x}\mathbb E_{\vec i}\big\|\rho^{Q_{i_1}\dots Q_{i_k}}_{\vec j,\vec x}-\rho^{Q_{i_1}}_{\vec j,\vec x}\otimes\dots\otimes\rho^{Q_{i_k}}_{\vec j,\vec x}\big\|_1^2.$$
--
--   **Formalization Note** Outcomes of probability $0$ contribute $0$ (their weight is $0$; the conditional quantities divide by $0$, which is $0$ in Lean). The product in the quantum error runs over the qudits of $\vec i$ (Theorem 17 prints $\rho^{Q_1}\otimes\dots\otimes\rho^{Q_k}$; see that item). The distortion bound is stated for Hermitian $\xi$, the operators on which the measurement channel (18), a map on states, acts.
-- source:
--   F. G. S. L. Brandão, A. W. Harrow, Product-state Approximations to Quantum Ground States, arXiv:1310.0017v2, Section 2.3, Eqs. (16), (19), (20) (pp. 15-17)

import Mathlib
import Definitions.hex_f7.hex_e1.Def_ProductStateApprox_Quantum
import Definitions.hex_d6.hex_7a.Def_ProductStateApprox_Classical

open Matrix
open scoped ComplexOrder

namespace ProductStateApprox

/-!
# The quantities of the de Finetti theorems without symmetry (Theorems 15 and 17) and the
# distortion property of Lemma 16

Brandão, Harrow, arXiv:1310.0017v2, Section 2.3 (pp. 15–17), Eqs. (16), (19), (20).

* `i⃗ = (i_1,…,i_k)` and `j⃗ = (j_1,…,j_m)` are **random disjoint ordered subsets** of `[n]`: the
  pair `(i⃗, j⃗)` is uniform over the pairs of tuples of distinct indices whose ranges are disjoint
  (`disjointPairs k m`).
* Theorem 15 (classical): `x⃗ ∼ p^{X_{j⃗}}`, `p_{X_{j⃗}=x⃗}` the conditional law, and
  `classicalDeFinettiError p k m` is the left side of (16),
  `E_{j⃗,x⃗} E_{i⃗} ‖p^{X_{i⃗}}_{X_{j⃗}=x⃗} − p^{X_{i_1}}_{X_{j⃗}=x⃗} ⊗ ⋯ ⊗ p^{X_{i_k}}_{X_{j⃗}=x⃗}‖₁²`.
* Theorem 17 (quantum): `x⃗` are the outcomes of `Λ^{⊗m}` on `Q_{j⃗}`, `ρ_{j⃗,x⃗}` the
  post-measurement state, and `quantumDeFinettiError ρ M k m` is the left side of (20),
  `E_{j⃗,x⃗} E_{i⃗} ‖ρ^{Q_{i_1}…Q_{i_k}}_{j⃗,x⃗} − ρ^{Q_{i_1}}_{j⃗,x⃗} ⊗ ⋯ ⊗ ρ^{Q_{i_k}}_{j⃗,x⃗}‖₁²`.
* Outcomes of probability `0` contribute `0` (their weight is `0`).
-/

variable {n : ℕ}

/-- The pairs `(i⃗, j⃗)` of tuples of distinct indices of lengths `k` and `m` with disjoint ranges
("disjoint ordered subsets of `[n]`"). -/
noncomputable def disjointPairs (n k m : ℕ) : Finset ((Fin k ↪ Fin n) × (Fin m ↪ Fin n)) :=
  Finset.univ.filter fun q => Disjoint (Finset.univ.map q.1) (Finset.univ.map q.2)

section Classical

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The law `p^{X_{j⃗}}(x⃗) = Pr[X_{j_1} = x_1, …, X_{j_m} = x_m]`. -/
def lawOn (p : (Fin n → α) → ℝ) {m : ℕ} (j : Fin m ↪ Fin n) (x : Fin m → α) : ℝ :=
  ∑ z, if z ∘ j = x then p z else 0

/-- The conditional marginal `p^{X_{i⃗}}_{X_{j⃗}=x⃗}(y⃗) = Pr[X_{i⃗} = y⃗, X_{j⃗} = x⃗] / Pr[X_{j⃗} = x⃗]`. -/
noncomputable def condLaw (p : (Fin n → α) → ℝ) {k m : ℕ} (i : Fin k ↪ Fin n) (j : Fin m ↪ Fin n)
    (x : Fin m → α) (y : Fin k → α) : ℝ :=
  (∑ z, if z ∘ i = y ∧ z ∘ j = x then p z else 0) / lawOn p j x

/-- The conditional single-site law `p^{X_a}_{X_{j⃗}=x⃗}(b) = Pr[X_a = b, X_{j⃗} = x⃗] / Pr[X_{j⃗} = x⃗]`. -/
noncomputable def condSiteLaw (p : (Fin n → α) → ℝ) {m : ℕ} (a : Fin n) (j : Fin m ↪ Fin n)
    (x : Fin m → α) (b : α) : ℝ :=
  (∑ z, if z a = b ∧ z ∘ j = x then p z else 0) / lawOn p j x

/-- The left side of (16): `E_{j⃗,x⃗} E_{i⃗}` of the squared `ℓ₁` distance between the conditional
`k`-marginal on `i⃗` and the product of its conditional single-site marginals, `(i⃗, j⃗)` uniform
over `disjointPairs n k m` and `x⃗ ∼ p^{X_{j⃗}}`. -/
noncomputable def classicalDeFinettiError (p : (Fin n → α) → ℝ) (k m : ℕ) : ℝ :=
  (∑ q ∈ disjointPairs n k m, ∑ x : Fin m → α, lawOn p q.2 x *
      (∑ y : Fin k → α, |condLaw p q.1 q.2 x y - ∏ l, condSiteLaw p (q.1 l) q.2 x (y l)|) ^ 2) /
    ((disjointPairs n k m).card : ℝ)

end Classical

section Quantum

variable {d : ℕ}

/-- The distortion bound (19) of Lemma 16 for a measurement `{M_x}` on `ℂ^d`: for every positive
integer `k` and every traceless (Hermitian) operator `ξ` on `(ℂ^d)^{⊗k}`,
`(18d)^{−k/2} ‖ξ‖₁ ≤ ‖Λ^{⊗k}(ξ)‖₁`. -/
def HasDistortionBound {X : Type} [Fintype X] [DecidableEq X] (M : X → Matrix (Fin d) (Fin d) ℂ) :
    Prop :=
  ∀ k : ℕ, 0 < k → ∀ ξ : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ, ξ.IsHermitian → ξ.trace = 0 →
    traceNorm ξ / (18 * (d : ℝ)) ^ ((k : ℝ) / 2) ≤ traceNorm (measPow M k ξ)

/-- The left side of (20): `E_{j⃗,x⃗} E_{i⃗}` of the squared trace distance between the marginal of
the post-measurement state `ρ_{j⃗,x⃗}` on `Q_{i_1}…Q_{i_k}` and the product of its single-qudit
marginals, `(i⃗, j⃗)` uniform over `disjointPairs n k m` and `x⃗` distributed as the outcomes of
`Λ^{⊗m}` on `Q_{j⃗}`. -/
noncomputable def quantumDeFinettiError {X : Type} [Fintype X]
    (ρ : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) (M : X → Matrix (Fin d) (Fin d) ℂ)
    (k m : ℕ) : ℝ :=
  (∑ q ∈ disjointPairs n k m, ∑ xs : Fin m → X, outcomeProb ρ M q.2 xs *
      traceNorm (marginalEmb q.1 (postState ρ M q.2 xs) -
        piTensor (Q := fun _ : Fin k => Fin d)
          (fun l => siteMarg (Q := fun _ : Fin n => Fin d) (postState ρ M q.2 xs) (q.1 l))) ^ 2) /
    ((disjointPairs n k m).card : ℝ)

end Quantum

end ProductStateApprox


