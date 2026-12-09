-- Prove2me | Definitions.hex_f1.hex_47.Def_SelfTestG5_Values
-- name    : SelfTestG5_Values
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T03:35:44.075664+00:00
-- url     : https://prove2.me/theorems/f1470e2e-260d-5464-837f-fc6dec6e1c8a
-- title:
--   Classical value of a two-player game and maximally entangled pure states
-- statement:
--   A classical strategy for a two-player game uses shared randomness: a finite probability vector $p$ over pairs of deterministic answer functions $(\alpha_k,\beta_k)$. Its winning probability is $\sum_kp_k\sum_{x,y}\pi(x,y)\,V(x,y,\alpha_k(x),\beta_k(y))$, and the **classical value** is the supremum of these (local randomness is a special case). The quantum value is the supremum of $\omega$ over finite-dimensional strategies (published `entangledValue`).
--
--   A pure state $\psi\in\mathbb C^{d_A}\otimes\mathbb C^{d_B}$ is **maximally entangled** if all its nonzero Schmidt coefficients are equal (Section 1): $\psi=r^{-1/2}\sum_{k<r}\alpha_k\otimes\beta_k$ for some $r\ge1$ and orthonormal families $(\alpha_k)$, $(\beta_k)$ (any Schmidt rank $r$, not necessarily full).
--
--   **Formalization Note** The published `DuanEP.Pure.IsMaximallyEntangled` is equivalent but is stated on $\ell^2(I)$ with a different import chain; the minimal finite-dimensional predicate is defined here instead.
-- source:
--   R. Chen, Robust self-testing of nonmaximal entanglement from a reduced inner product game, arXiv:2609.24349v1, Section 1, p. 1; Corollary 2.5, p. 4

import Mathlib
import Definitions.hex_74.hex_4d.Def_SelfTestG5_QPR

/-!
# Classical value of a two-player game and maximally entangled pure states

R. Chen, arXiv:2609.24349v1, Section 1 (p. 1, "a maximally entangled state–one whose nonzero
Schmidt coefficients are all equal") and Corollary 2.5 (p. 4).

* A classical strategy for a game `G` (the published `SelfTestG5.QPR.Game`) uses shared
  randomness: a finite probability vector `p` over deterministic answer functions
  `α_k : X → A`, `β_k : Y → B`. Its winning probability is
  `Σ_k p_k Σ_{x,y} π(x, y) [V(x, y, α_k x, β_k y)]`, and the **classical value** is the supremum of
  these. (Local randomness is a special case of shared randomness.)
* The quantum value is the published `SelfTestG5.QPR.entangledValue`: the supremum of the
  winning probability over all finite-dimensional strategies (mixed states, POVMs).
* A pure state `ψ ∈ ℂ^{ιA} ⊗ ℂ^{ιB}` is **maximally entangled** if its nonzero Schmidt coefficients
  are all equal: `ψ = r^{−1/2} Σ_{k<r} α_k ⊗ β_k` for some `r ≥ 1` and orthonormal families
  `(α_k)`, `(β_k)` (any Schmidt rank `r`, not necessarily full).
-/

open Matrix

namespace SelfTestG5

noncomputable section

open Classical in
/-- The classical value of a two-player game: the supremum, over finite shared-randomness mixtures
`p` of deterministic strategies `(α_k, β_k)`, of the winning probability
`Σ_k p_k Σ_{x,y} π(x, y) [V(x, y, α_k x, β_k y)]`. -/
def classicalValue {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : SelfTestG5.QPR.Game X Y A B) : ℝ :=
  sSup {t : ℝ | ∃ (n : ℕ) (p : Fin n → ℝ) (α : Fin n → X → A) (β : Fin n → Y → B),
    (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 ∧
    t = ∑ k, p k * ∑ x, ∑ y,
      G.questionWeight x y * (if G.predicate x y (α k x) (β k y) = true then 1 else 0)}

/-- A pure bipartite vector `ψ` is maximally entangled: `ψ = r^{−1/2} Σ_{k<r} α_k ⊗ β_k` with
`r ≥ 1` and orthonormal families `(α_k)` in `ℂ^{ιA}`, `(β_k)` in `ℂ^{ιB}` (all nonzero Schmidt
coefficients equal to `r^{−1/2}`). -/
def IsMaximallyEntangled {ιA ιB : Type} [Fintype ιA] [Fintype ιB] (ψ : ιA × ιB → ℂ) : Prop :=
  ∃ (r : ℕ) (α : Fin r → ιA → ℂ) (β : Fin r → ιB → ℂ), 1 ≤ r ∧
    (∀ k l, star (α k) ⬝ᵥ α l = if k = l then 1 else 0) ∧
    (∀ k l, star (β k) ⬝ᵥ β l = if k = l then 1 else 0) ∧
    ψ = fun p => ((Real.sqrt r)⁻¹ : ℂ) * ∑ k, α k p.1 * β k p.2

end

end SelfTestG5


