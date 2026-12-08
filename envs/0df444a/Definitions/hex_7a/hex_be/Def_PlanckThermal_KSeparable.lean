-- Prove2me | Definitions.hex_7a.hex_be.Def_PlanckThermal_KSeparable
-- name    : PlanckThermal_KSeparable
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:11:29.798735+00:00
-- url     : https://prove2.me/theorems/7abe50bc-bebd-5298-9c15-23808af7f5c2
-- title:
--   Local operators and $k$-separable states of a multipartite $S+M$
-- statement:
--   The total system $S+M$ is a tensor product of finitely many factors; the factors that are sites of $S$ are marked. For an operator $h$ on one factor, $\mathbb 1\otimes\cdots\otimes h\otimes\cdots\otimes\mathbb 1$ acts as $h$ on that factor and trivially elsewhere (B.18).
--
--   A state is **$k$-separable** (B.19) if it is a convex combination
--
--   $$
--   \rho=\sum_\alpha w_\alpha\,\rho^{(\alpha_1)}_{SM_{\alpha_1}}\otimes\rho^{(\alpha_2)}_{SM_{\alpha_2}}\otimes\cdots,
--   $$
--
--   where for each $\alpha$ the sets $SM_{\alpha_1},SM_{\alpha_2},\dots$ form a partition of the factors of $S+M$ (which may depend on $\alpha$), each containing at most $k$ sites of $S$, and each $\rho^{(\alpha_i)}$ is a density matrix on its block.
--
--   This is the notion of "at most $k$-partite entanglement on $S$" used in the QFI bound (B.22).
--
--   **Formalization Note** Basis states are configurations $(x:\iota)\to\mathrm{loc}(x)$; a partition into $r$ blocks is a map $\iota\to\{0,\dots,r-1\}$, and a block product state is given entrywise as the product of the block density matrices.
-- source:
--   Abiuso, Rolandi, Calsamiglia, Sekatski, Perarnau-Llobet, An information-theoretic proof of the Planckian bound for thermalization, arXiv:2506.19188v1, Supplemental Material B.i, Eqs. (B.18)–(B.19), p. SM 4 (PDF p. 11)

import Mathlib
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic

open Matrix

namespace PlanckThermal

/-!
# Multipartite systems, local terms and `k`-separable states

arXiv:2506.19188v1, Supplemental Material B.i, "A comment on entanglement", Eqs. (B.18)–(B.19),
p. SM 4.

The total system `S + M` is a tensor product of finitely many factors labelled by `ι`, the factor
`x : ι` having Hilbert space `ℂ^{loc x}`; a basis state is a configuration `(x : ι) → loc x`. A
predicate `site` marks the factors that are sites of `S` (the others belong to `M`).

* `siteOp x₀ h` is the operator `I ⊗ ⋯ ⊗ h ⊗ ⋯ ⊗ I` acting as `h` on factor `x₀` and trivially on
  every other factor (B.18).
* A **block product state** for a partition `blk : ι → Fin r` of the factors into `r` blocks is a
  tensor product `ρ_{(1)} ⊗ ρ_{(2)} ⊗ ⋯` of density matrices, one per block.
* `ρ` is **`k`-separable** (B.19) if it is a convex combination `Σ_α w_α ρ_α` of block product
  states, where each `ρ_α` may use its own partition of the factors of `S + M`, and every block of
  every partition contains at most `k` sites of `S`.
-/

variable {ι : Type} [Fintype ι] [DecidableEq ι] (loc : ι → Type) [∀ x, Fintype (loc x)]
  [∀ x, DecidableEq (loc x)]

/-- `I ⊗ ⋯ ⊗ h ⊗ ⋯ ⊗ I`: the operator `h` acting on the factor `x₀` only (Eq. (B.18)). -/
def siteOp (x₀ : ι) (h : Matrix (loc x₀) (loc x₀) ℂ) :
    Matrix ((x : ι) → loc x) ((x : ι) → loc x) ℂ :=
  Matrix.of fun a b => if ∀ x, x ≠ x₀ → a x = b x then h (a x₀) (b x₀) else 0

/-- `ρ` is the tensor product, over the blocks `c` of the partition `blk`, of density matrices on
the blocks. -/
def IsBlockProduct {r : ℕ} (blk : ι → Fin r)
    (ρ : Matrix ((x : ι) → loc x) ((x : ι) → loc x) ℂ) : Prop :=
  ∃ σ : (c : Fin r) → Matrix ((x : {x // blk x = c}) → loc x) ((x : {x // blk x = c}) → loc x) ℂ,
    (∀ c, IsDensity (σ c)) ∧ ∀ a b, ρ a b = ∏ c, σ c (fun x => a x) (fun x => b x)

/-- `k`-separability (Eq. (B.19)): `ρ = Σ_α w_α ρ_α`, `w` a probability vector, each `ρ_α` a block
product state for a partition (depending on `α`) whose blocks each contain at most `k` factors
satisfying `site`. -/
def IsKSeparable (k : ℕ) (site : ι → Prop) [DecidablePred site]
    (ρ : Matrix ((x : ι) → loc x) ((x : ι) → loc x) ℂ) : Prop :=
  ∃ (N : ℕ) (w : Fin N → ℝ) (r : Fin N → ℕ) (blk : (α : Fin N) → ι → Fin (r α))
    (σ : Fin N → Matrix ((x : ι) → loc x) ((x : ι) → loc x) ℂ),
    (∀ α, 0 ≤ w α) ∧ ∑ α, w α = 1 ∧
    (∀ α, IsBlockProduct loc (blk α) (σ α)) ∧
    (∀ α c, (Finset.univ.filter (fun x => site x ∧ blk α x = c)).card ≤ k) ∧
    ρ = ∑ α, ((w α : ℝ) : ℂ) • σ α

end PlanckThermal


