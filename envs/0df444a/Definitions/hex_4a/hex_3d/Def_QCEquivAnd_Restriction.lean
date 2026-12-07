-- Prove2me | Definitions.hex_4a.hex_3d.Def_QCEquivAnd_Restriction
-- name    : QCEquivAnd_Restriction
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:10:55.624752+00:00
-- url     : https://prove2.me/theorems/4a3d7898-44ac-5b3f-a2a7-516fe0fc3581
-- title:
--   Restrictions, max-degree restrictions and semi-adaptive (max-degree) restriction trees
-- statement:
--   1. A **restriction** is a map $\rho:\iota\to\{0,1,*\}$; variables with $\rho(x_i)\in\{0,1\}$ are fixed, those with $\rho(x_i)=*$ are free. $Q|_\rho$ substitutes the fixed values into $Q$ (Definition 3.1).
--   2. $\rho$ is a **max-degree restriction** of $Q$ if $\deg(Q|_\rho)=|\rho^{-1}(*)|$ (Definition 3.2).
--   3. A **semi-adaptive restriction tree of depth $d$** is a collection $D$ of $2^d$ restrictions for which there is a set $V$ of **core variables** with $|V|=d$ such that every $\rho\in D$ fixes every variable outside $V$ to $0$ or $1$, and for every $\alpha\in\{0,*\}^V$ there is a unique $\rho\in D$ agreeing with $\alpha$ on $V$ (Definition 3.3).
--   4. $D$ is a **max-degree restriction tree** for $Q$ if every $\rho\in D$ is a max-degree restriction of $Q$ (Definition 3.4).
--
--   The core set $V$ is fixed for the whole tree, while the values of the non-core variables may depend on the assignment to $V$; these trees are the combinatorial certificate of large sparsity used in Lemma 3.7 and Section 4.
--
--   **Formalization Note** A restriction is `ι → Option Bool` with `none` = $*$. $Q|_\rho$ is the multilinear representation of $x\mapsto Q(\rho\text{-filled }x)$, a polynomial in which only free variables occur. An assignment $\alpha\in\{0,*\}^V$ is given by its star set $A\subseteq V$. `coreVars D` is the set of variables left free by some member; for a tree it is $V$. `IsMaxDegree` is defined for every $Q$ (Definition 3.2 assumes $Q\neq0$); the degree of the zero polynomial is $0$ as in Example 3.5.
-- source:
--   S. K. Bhattacharya, F. Byramji, A. Chattopadhyay, Y. Dahiya, S. Lovett, Quantum–Classical Equivalence for And-Functions, arXiv:2606.03249v1, pp. 9–10, Definitions 3.1, 3.2, 3.3, 3.4

import Mathlib
import Definitions.hex_28.hex_09.Def_QCEquivAnd_Poly

/-!
# Restrictions, max-degree restrictions and semi-adaptive (max-degree) restriction trees

arXiv:2606.03249v1, Definitions 3.1–3.4, pp. 9–10.

Conventions.
* A restriction `ρ : ι → {0,1,∗}` is `ι → Option Bool`: `some b` fixes the variable to `b`,
  `none` is `∗` (free).
* `Q|ρ` substitutes the fixed values; it is represented as a multilinear polynomial in all the
  variables of `ι`, in which only the free variables occur.
-/

noncomputable section

open Finset

namespace QCEquivAnd

/-- A restriction `ρ : ι → {0,1,∗}` (Definition 3.1, p. 9); `none` is `∗`. -/
abbrev Restriction (ι : Type*) := ι → Option Bool

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The free variables `ρ⁻¹(∗)`. -/
def Restriction.free (ρ : Restriction ι) : Finset ι := univ.filter fun i => ρ i = none

/-- Substitute the fixed values of `ρ` into `x`: `(ρ.fill x)_i = ρ(i)` if fixed, `x_i` if free. -/
def Restriction.fill (ρ : Restriction ι) (x : Cube ι) : Cube ι := fun i => (ρ i).getD (x i)

/-- The restricted function `h|ρ` on `{0,1}^ι`; it depends only on the free variables. -/
def restrictFn (ρ : Restriction ι) (h : Cube ι → ℝ) : Cube ι → ℝ := fun x => h (ρ.fill x)

/-- The restricted polynomial `Q|ρ` (Definition 3.1): substitute `x_i = ρ(x_i)` for every fixed
variable. -/
def MLPoly.restrict (Q : MLPoly ι) (ρ : Restriction ι) : MLPoly ι := toPoly (restrictFn ρ Q.eval)

/-- `ρ` is a max-degree restriction of `Q` (Definition 3.2, p. 10): `deg(Q|ρ) = |ρ⁻¹(∗)|`. -/
def IsMaxDegree (Q : MLPoly ι) (ρ : Restriction ι) : Prop :=
  (Q.restrict ρ).deg = ρ.free.card

/-- The assignment `α ∈ {0,∗}^V` whose star set is `A` (`α(x_i) = ∗` iff `i ∈ A`). -/
def starAssign (A : Finset ι) (i : ι) : Option Bool := if i ∈ A then none else some false

/-- A semi-adaptive restriction tree of depth `d` (Definition 3.3, p. 10): a collection `D` of
`2^d` restrictions with a set `V` of core variables, `|V| = d`, such that every `ρ ∈ D` fixes
every variable outside `V` to `0` or `1`, and for every `α ∈ {0,∗}^V` (given by its star set
`A ⊆ V`) there is a unique `ρ ∈ D` agreeing with `α` on `V`. -/
def IsSemiAdaptiveTree (d : ℕ) (D : Finset (Restriction ι)) : Prop :=
  D.card = 2 ^ d ∧ ∃ V : Finset ι, V.card = d ∧
    (∀ ρ ∈ D, ∀ i ∉ V, ρ i ≠ none) ∧
    ∀ A ⊆ V, ∃! ρ, ρ ∈ D ∧ ∀ i ∈ V, ρ i = starAssign A i

open Classical in
/-- The core variables of a semi-adaptive restriction tree: the variables left free by some
member (for a tree, exactly the set `V` of Definition 3.3). -/
def coreVars (D : Finset (Restriction ι)) : Finset ι := univ.filter fun i => ∃ ρ ∈ D, ρ i = none

/-- `D` is a max-degree restriction tree for `Q` (Definition 3.4, p. 10): every member is a
max-degree restriction of `Q`. -/
def IsMaxDegTree (Q : MLPoly ι) (D : Finset (Restriction ι)) : Prop :=
  ∀ ρ ∈ D, IsMaxDegree Q ρ

end QCEquivAnd


