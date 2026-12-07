-- Prove2me | Definitions.hex_f0.hex_85.Def_QCEquivAnd_Gates
-- name    : QCEquivAnd_Gates
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:11:52.930522+00:00
-- url     : https://prove2.me/theorems/f0851b4d-d64e-5b75-9102-52c68e0c817d
-- title:
--   $\mathrm{Or}_n$, $\mathrm{And}_n\circ\mathrm{Or}_2$ and the restriction trees of Examples 3.5 and 3.6
-- statement:
--   1. $\mathrm{Or}_n(x_1,\dots,x_n)=1$ iff some $x_i=1$, and $(\mathrm{And}_n\circ\mathrm{Or}_2)(x_1,\dots,x_n,y_1,\dots,y_n)=\mathrm{And}_n(\mathrm{Or}_2(x_1,y_1),\dots,\mathrm{Or}_2(x_n,y_n))$.
--   2. Example 3.5's family: $D=\{\rho:\{x_1,\dots,x_n\}\to\{0,*\}\}$.
--   3. Example 3.6's family: for $\rho_x\in\{0,*\}^{\{x_1,\dots,x_n\}}$ let $\rho_y^{\rho_x}(y_i)=0$ if $\rho_x(x_i)=*$ and $1$ if $\rho_x(x_i)=0$; $D=\{\rho_x\cup\rho_y^{\rho_x}\}$.
--
--   These are the two worked examples of the definitions of Section 3.
--
--   **Formalization Note** $\rho_x$ is indexed by its star set $A\subseteq[n]$.
-- source:
--   S. K. Bhattacharya, F. Byramji, A. Chattopadhyay, Y. Dahiya, S. Lovett, Quantum–Classical Equivalence for And-Functions, arXiv:2606.03249v1, p. 10, Examples 3.5 and 3.6

import Mathlib
import Definitions.hex_4a.hex_3d.Def_QCEquivAnd_Restriction

/-!
# `Or_n`, `And_n ∘ Or_2` and the restriction trees of Examples 3.5 and 3.6

arXiv:2606.03249v1, Examples 3.5 and 3.6, p. 10.
-/

noncomputable section

open Finset

namespace QCEquivAnd

/-- `Or_n(x₁, …, x_n)`. -/
def orFn (n : ℕ) : Cube (Fin n) → Bool := fun x => decide (∃ i, x i = true)

/-- `(And_n ∘ Or_2)(x₁,…,x_n, y₁,…,y_n) = And_n(Or_2(x₁,y₁), …, Or_2(x_n,y_n))`, with `x_i` the
variable `inl i` and `y_i` the variable `inr i`. -/
def andOrFn (n : ℕ) : Cube (Fin n ⊕ Fin n) → Bool :=
  fun z => decide (∀ i, (z (Sum.inl i) || z (Sum.inr i)) = true)

/-- Example 3.5: `D = {ρ : {x₁,…,x_n} → {0, ∗}}`. -/
def orTree (n : ℕ) : Finset (Restriction (Fin n)) := univ.filter fun ρ => ∀ i, ρ i ≠ some true

/-- Example 3.6: for `ρ_x ∈ {0,∗}^{x₁,…,x_n}` (given by its star set `A`), `ρ_y^{ρ_x}(y_i) = 0` if
`ρ_x(x_i) = ∗` and `1` if `ρ_x(x_i) = 0`. -/
def andOrLeaf {n : ℕ} (A : Finset (Fin n)) : Restriction (Fin n ⊕ Fin n)
  | Sum.inl i => if i ∈ A then none else some false
  | Sum.inr i => if i ∈ A then some false else some true

/-- Example 3.6: `D = {ρ_x ∪ ρ_y^{ρ_x} : ρ_x ∈ {0,∗}^{x₁,…,x_n}}`. -/
def andOrTree (n : ℕ) : Finset (Restriction (Fin n ⊕ Fin n)) := univ.image andOrLeaf

end QCEquivAnd


