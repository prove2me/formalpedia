-- Prove2me | Definitions.hex_15.hex_9e.Def_PrivAmpRenyi_Randomizing
-- name    : PrivAmpRenyi_Randomizing
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:07:53.429257+00:00
-- url     : https://prove2.me/theorems/159e44ff-33b5-55e4-9827-7b595a63443d
-- title:
--   Definition 4 — $\lambda$-randomizing families of channels and of hash functions
-- statement:
--   **Definition 4 (Randomizing family of channels).** A family of channels $\{\mathcal R^h_{A\to C}:h\in\mathcal H\}$ with distribution $p$ is **$\lambda$-randomizing** if, for any $\rho_{AE}\in\mathrm L(A\otimes E)$,
--
--   $$
--   \mathbb E_{h\sim p}\big\|(\mathcal R^h-\mathcal U)(\rho_{AE})\big\|_2\le\lambda\,\|\rho_{AE}\|_2 .
--   $$
--
--   In the CQ case, a family of hash functions $h:\mathcal A\to\mathcal C$ is $\lambda$-randomizing if the condition holds for every CQ operator $\rho_{AE}$, with $\mathcal R^h$ the hash channel of $h$.
--
--   The condition bounds the expectation of the Schatten 2-norm (not its square) and is required for all operators $\rho_{AE}$, not only states.
--
--   **Formalization Note** $\mathcal H$ is an arbitrary set with a probability mass function $p$ (no finiteness). The expectation of the nonnegative norm is the sum $\sum_h p(h)\,\|\cdot\|_2$ in $[0,\infty]$, which needs no summability side condition. $(\mathcal R^h-\mathcal U)(\rho_{AE})$ is $((\mathcal R^h-\mathcal U)\otimes\mathrm{id}_E)(\rho_{AE})$. The paper leaves the side system $E$ implicit; the definition takes the finite side system $E$ as an explicit parameter, so "$\lambda$-randomizing" is relative to a given $E$. The definition is stated for any family of linear maps; the theorems require channels where the paper does. The family of hash functions is a map $h\mapsto\mathrm{hash}_h$ from $\mathcal H$ to functions $\mathcal A\to\mathcal C$.
-- source:
--   Dupuis, Privacy amplification and decoupling without smoothing, arXiv:2105.05342v2, Definition 4, p. 7

import Mathlib
import Definitions.hex_58.hex_b8.Def_WHMultiplicativity_schattenNorm
import Definitions.hex_81.hex_3d.Def_PrivAmpRenyi_Basic
import Definitions.hex_56.hex_b3.Def_PrivAmpRenyi_Channels

open Matrix
open scoped Kronecker ComplexOrder ENNReal

namespace PrivAmpRenyi

/-!
# λ-randomizing families of channels (Definition 4)

Dupuis, arXiv:2105.05342v2, Definition 4, p. 7. A family of channels `{R^h_{A→C} : h ∈ 𝓗}` with
distribution `p` is **λ-randomizing** if, for any `ρ_AE ∈ L(A ⊗ E)`,

`𝔼_{h∼p} ‖(R^h − U)(ρ_AE)‖₂ ≤ λ ‖ρ_AE‖₂`.

In the CQ case, a family of hash functions is λ-randomizing if the condition holds for every CQ
`ρ_AE`.

**Formalization Note.** `𝓗` is an arbitrary type with a probability mass function `p : PMF 𝓗`
(the paper's "probability distribution p on 𝓗"; no finiteness). The expectation of the
nonnegative norm is `∑' h, p h * ‖·‖₂` in `ℝ≥0∞`, which needs no summability side condition.
`(R^h − U)(ρ_AE)` is `((R^h − U) ⊗ id_E)(ρ_AE)` (`tensorId`). `‖·‖₂` is the Schatten 2-norm, the
published `WHMultiplicativity.schattenNorm 2`. The paper leaves the side system `E` implicit; here
it is an explicit argument, so the condition is stated relative to a given finite `E`. The
definition applies to any family of linear maps; theorems require channels where the paper does.
-/

/-- **Definition 4** (p. 7). `{R^h}` with distribution `p` is `λ`-randomizing (relative to the side
system `E`): `𝔼_h ‖((R^h − U) ⊗ id_E)(X)‖₂ ≤ λ ‖X‖₂` for every `X ∈ L(A ⊗ E)`. -/
def IsRandomizing (E : Type*) [Fintype E] [DecidableEq E] {A C H : Type*} [Fintype A]
    [DecidableEq A] [Fintype C] [DecidableEq C] (p : PMF H)
    (R : H → (Matrix A A ℂ →ₗ[ℂ] Matrix C C ℂ)) (lam : ℝ) : Prop :=
  ∀ X : Matrix (A × E) (A × E) ℂ,
    ∑' h, p h * ENNReal.ofReal
        (WHMultiplicativity.schattenNorm 2 (tensorId (R h - unifChannel A C) X)) ≤
      ENNReal.ofReal (lam * WHMultiplicativity.schattenNorm 2 X)

/-- **Definition 4**, CQ case (p. 7). A family of hash functions `h ↦ hash h : 𝒜 → 𝒞` with
distribution `p` is `λ`-randomizing (relative to `E`) if
`𝔼_h ‖((R^h − U) ⊗ id_E)(X)‖₂ ≤ λ ‖X‖₂` for every CQ operator `X ∈ L(A ⊗ E)`, `R^h` the hash
channel of `hash h`. -/
def IsRandomizingCQ (E : Type*) [Fintype E] [DecidableEq E] {A C H : Type*} [Fintype A]
    [DecidableEq A] [Fintype C] [DecidableEq C] (p : PMF H) (hash : H → A → C) (lam : ℝ) :
    Prop :=
  ∀ X : Matrix (A × E) (A × E) ℂ, IsCQ X →
    ∑' h, p h * ENNReal.ofReal
        (WHMultiplicativity.schattenNorm 2 (tensorId (hashChannel (hash h) - unifChannel A C) X)) ≤
      ENNReal.ofReal (lam * WHMultiplicativity.schattenNorm 2 X)

end PrivAmpRenyi


