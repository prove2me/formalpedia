-- Prove2me | Definitions.hex_9e.hex_6a.Def_SelDisclosure_IsTruthLeaning
-- name    : SelDisclosure_IsTruthLeaning
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:16.735493+00:00
-- url     : https://prove2.me/theorems/9e6a32b3-e919-55b4-b3f4-35ba01100fd9
-- title:
--   Perturbed games and truth-leaning equilibria of 𝒢_N
-- statement:
--   Given $\epsilon=(\epsilon_t,\epsilon_{t|t})_t$, the perturbed game $\mathcal G^\epsilon_N$ has the same types and type distribution, but type $t$'s payoff to reporting $t$ is $\mathbb E_{\beta(\cdot\mid t)}[\theta]+\epsilon_t$, and with probability $\epsilon_{t|t}$ type $t$ is a commitment type that reports its full dataset. A **truth-leaning equilibrium** is an equilibrium of $\mathcal G_N$ that is the limit of equilibria of $\epsilon$-perturbed games as $\epsilon\to0$ (Hart, Kremer and Perry 2017).
--
--   **Formalization Note** Perturbations are positive ($\epsilon_t>0$, $\epsilon_{t|t}\in(0,1)$) and tend to $0$ along a sequence; the equilibria of the perturbed games converge to $(\sigma,\beta)$ pointwise (strategies and beliefs; the game is finite, so all norms agree).
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Section 2.1, p. 7 (PDF 8); Section 6, p. 24 (PDF 25)

import Mathlib
import Definitions.hex_8f.hex_2b.Def_SelDisclosure_IsFinPBE

open Filter Topology

namespace SelDisclosure

variable {J : ℕ} {D : Type*} [Fintype D] [DecidableEq D]

/-- An equilibrium of the perturbed game `𝒢_N^ε` (Gao, arXiv:2204.07191v3, Section 2.1,
p. 7 (PDF 8), after Hart, Kremer and Perry (2017)), with `ε = (ε_t, ε_{t|t})_t`: with probability
`κ c = ε_{c|c}` the type `c` is a commitment type that reports its full dataset `c`; with
probability `1 - κ c` it is strategic and plays `s c`, which only uses messages maximizing the
perturbed payoff `E_{β(·|m)}[θ] + ε_c · [m = c]`; beliefs follow Bayes' rule on path. -/
def IsPerturbedEq (G : Game J D) (N : ℕ) (GN : ℕ → ℝ) (ε κ : (D → ℕ) → ℝ)
    (σ : (D → ℕ) → (D → ℕ) → ℝ) (β : (D → ℕ) → Fin J → ℝ) : Prop :=
  IsFinStrategy N σ ∧ (∀ m ∈ countTypes D N, IsBeliefVec (β m)) ∧
    FinBayesConsistent G N GN σ β ∧
    ∃ s : (D → ℕ) → (D → ℕ) → ℝ, IsFinStrategy N s ∧
      (∀ c ∈ countTypes D N, ∀ m,
        σ c m = κ c * (if m = c then 1 else 0) + (1 - κ c) * s c m) ∧
      ∀ c ∈ countTypes D N, ∀ m, s c m ≠ 0 → ∀ m', m' ≤ c →
        postMean G β m' + (if m' = c then ε c else 0) ≤
          postMean G β m + (if m = c then ε c else 0)

/-- Truth-leaning equilibrium of the finite-data game `𝒢_N` (Section 2.1, p. 7 (PDF 8);
Section 6, p. 24 (PDF 25)): an equilibrium `(σ, β)` of `𝒢_N` that is the limit of equilibria
`(σ_n, β_n)` of perturbed games `𝒢_N^{ε_n}` with all perturbations `ε_{n,t} > 0`,
`ε_{n,t|t} ∈ (0,1)` tending to `0`. -/
def IsTruthLeaning (G : Game J D) (N : ℕ) (GN : ℕ → ℝ) (σ : (D → ℕ) → (D → ℕ) → ℝ)
    (β : (D → ℕ) → Fin J → ℝ) : Prop :=
  IsFinPBE G N GN σ β ∧
  ∃ (ε κ : ℕ → (D → ℕ) → ℝ) (σs : ℕ → (D → ℕ) → (D → ℕ) → ℝ)
    (βs : ℕ → (D → ℕ) → Fin J → ℝ),
    (∀ n c, 0 < ε n c) ∧ (∀ n c, 0 < κ n c ∧ κ n c < 1) ∧
    (∀ c, Tendsto (fun n => ε n c) atTop (𝓝 0)) ∧
    (∀ c, Tendsto (fun n => κ n c) atTop (𝓝 0)) ∧
    (∀ n, IsPerturbedEq G N GN (ε n) (κ n) (σs n) (βs n)) ∧
    (∀ c ∈ countTypes D N, ∀ m ∈ countTypes D N,
      Tendsto (fun n => σs n c m) atTop (𝓝 (σ c m))) ∧
    (∀ m ∈ countTypes D N, ∀ j, Tendsto (fun n => βs n m j) atTop (𝓝 (β m j)))

end SelDisclosure


