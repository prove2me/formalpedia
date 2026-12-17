-- Prove2me | Definitions.hex_0c.hex_2b.Def_StableFairRandom_AlkanGale
-- name    : StableFairRandom_AlkanGale
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:36:34.478559+00:00
-- url     : https://prove2.me/theorems/0c2b1a74-0c92-576c-8b1d-a8a13453282a
-- title:
--   Choice functions, Alkan–Gale conditions, AG-preference and AG-stability
-- statement:
--   On a finite coordinate set $E$ (p. 8):
--
--   * A **choice function** is $C:\mathbb R^E_+\to\mathbb R^E_+$ with $C(x)\le x$. It is **continuous** if $x_m\to x$ implies $C(x_m)\to C(x)$; **consistent** if $C(x)\le y\le x\Rightarrow C(y)=C(x)$; **persistent** if $y\le x\Rightarrow C(y)\ge C(x)\wedge y$; **size-monotone** if $y\le x\Rightarrow\|C(y)\|_1\le\|C(x)\|_1$. The Section 3.1 bound is $C(x)_a\le q$.
--   * **AG-preference** (Definition 3.1): $x\succeq^{AG}x'$ iff $C(x\vee x')=x$.
--   * **Satiation** (p. 9): $x$ is $a$-satiated if $C(y)_a\le x_a$ for all $y\ge x$.
--   * An **allocation problem** $(I,J,(C_k))$ with worker choice functions on $\mathbb R^J$ and firm choice functions on $\mathbb R^I$; $\pi\in\mathbb R^A_+$ is **AG-stable** (Definition 3.2) if $\pi_k=C_k(\pi_k)$ for every $k$ and, for every $(i,j)$, $\pi_i$ is $j$-satiated or $\pi_j$ is $i$-satiated.
--   * The **unanimity orders** (Theorem 3.4): $\pi\le_I\pi'$ iff $\pi'_i\succeq^{AG}_i\pi_i$ for every worker; $\pi\le_J\pi'$ iff $\pi'_j\succeq^{AG}_j\pi_j$ for every firm.
--   * A set **forms a distributive lattice under** a relation $r$ if some distributive lattice structure on it has order exactly $r$.
--
--   **Formalization Note** Choice functions are functions on $\mathbb R^E$; every condition quantifies only over nonnegative inputs, so values off $\mathbb R^E_+$ are irrelevant. Continuity is `ContinuousOn C ℝ^E_+`, $\|\cdot\|_1=\sum_a|\cdot|$.
-- source:
--   Imamura and Kawase, Stable and Fair Random Allocations in a Two-Sided Discrete-Concave Market, arXiv:2606.18574v2, Section 3.1 (Definitions 3.1, 3.2), pp. 8–9

import Mathlib
import Definitions.hex_01.hex_95.Def_StableFairRandom_Choice

/-!
# Choice functions, the Alkan–Gale conditions, AG-preference and AG-stability

Imamura and Kawase, arXiv:2606.18574v2, Section 3.1 (pp. 8–9): choice functions and their
continuity, consistency, persistence and size monotonicity; Definition 3.1 (AG-preference);
satiation and Definition 3.2 (AG-stability); the unanimity orders of Theorem 3.4 on the two
sides; and "forms a distributive lattice under an order".

**Formalization Note.** A choice function `C : ℝ^E_+ → ℝ^E_+` is a function on `E → ℝ`
whose values off `ℝ^E_+` are never used: every condition quantifies over nonnegative inputs.
Continuity is `ContinuousOn C ℝ^E_+` (sequential continuity on a metric space). `‖·‖₁` is
`Σ_a |·|`. A matrix `π : I → J → ℝ` has worker bundles `π i` and firm bundles `col π j`.
-/

namespace StableFairRandom

/-- A **choice function** on `ℝ^E_+` (p. 8): `0 ≤ C(x) ≤ x` for every `x ∈ ℝ^E_+`. -/
def IsChoiceFunction {E : Type*} (C : (E → ℝ) → E → ℝ) : Prop :=
  ∀ x, 0 ≤ x → 0 ≤ C x ∧ C x ≤ x

/-- **Continuity** (p. 8): `x_m → x` in `ℝ^E_+` implies `C(x_m) → C(x)`. -/
def IsContinuousCF {E : Type*} (C : (E → ℝ) → E → ℝ) : Prop :=
  ContinuousOn C {x | 0 ≤ x}

/-- **Consistency** (p. 8): `C(x) ≤ y ≤ x ⟹ C(y) = C(x)`. -/
def IsConsistentCF {E : Type*} (C : (E → ℝ) → E → ℝ) : Prop :=
  ∀ x y, 0 ≤ x → 0 ≤ y → C x ≤ y → y ≤ x → C y = C x

/-- **Persistence** (p. 8): `y ≤ x ⟹ C(y) ≥ C(x) ∧ y`. -/
def IsPersistentCF {E : Type*} (C : (E → ℝ) → E → ℝ) : Prop :=
  ∀ x y, 0 ≤ x → 0 ≤ y → y ≤ x → C x ⊓ y ≤ C y

/-- **Size monotonicity** (p. 8): `y ≤ x ⟹ ‖C(y)‖₁ ≤ ‖C(x)‖₁`. -/
def IsSizeMonotoneCF {E : Type*} [Fintype E] (C : (E → ℝ) → E → ℝ) : Prop :=
  ∀ x y, 0 ≤ x → 0 ≤ y → y ≤ x → ∑ a, |C y a| ≤ ∑ a, |C x a|

/-- The standing bound of Section 3.1 (p. 8): `C(x)_a ≤ q` for every `x ∈ ℝ^E_+` and `a`. -/
def IsBoundedCF (q : ℕ) {E : Type*} (C : (E → ℝ) → E → ℝ) : Prop :=
  ∀ x, 0 ≤ x → ∀ a, C x a ≤ (q : ℝ)

/-- **AG-preference** (Definition 3.1, p. 8): `x ⪰^AG x′` iff `C(x ∨ x′) = x`. -/
def AGPref {E : Type*} (C : (E → ℝ) → E → ℝ) (x x' : E → ℝ) : Prop :=
  C (x ⊔ x') = x

/-- **Satiation** (p. 9): the bundle `x` is `a`-satiated if `C(y)_a ≤ x_a` for all `y ≥ x`. -/
def IsSatiated {E : Type*} (C : (E → ℝ) → E → ℝ) (x : E → ℝ) (a : E) : Prop :=
  ∀ y, x ≤ y → C y a ≤ x a

/-- An **allocation problem** `(I, J, (C_k)_{k ∈ I ∪ J})` with choice functions (p. 8):
`CW i : ℝ^J → ℝ^J` for each worker and `CF j : ℝ^I → ℝ^I` for each firm. -/
structure AGMarket (I J : Type*) where
  CW : I → (J → ℝ) → J → ℝ
  CF : J → (I → ℝ) → I → ℝ

variable {I J : Type*}

/-- **AG-stability** (Definition 3.2, p. 9): `π ∈ ℝ^A_+` with `π_k = C_k(π_k)` for every agent
and, for every pair `(i, j)`, `π_i` is `j`-satiated or `π_j` is `i`-satiated. -/
def AGMarket.IsAGStable (N : AGMarket I J) (π : I → J → ℝ) : Prop :=
  0 ≤ π ∧ (∀ i, π i = N.CW i (π i)) ∧ (∀ j, col π j = N.CF j (col π j)) ∧
    ∀ i j, IsSatiated (N.CW i) (π i) j ∨ IsSatiated (N.CF j) (col π j) i

/-- The workers' unanimity order induced by `(⪰^AG_i)_{i ∈ I}` (Theorem 3.4, p. 9):
`π ≤_I π′` iff `π′_i ⪰^AG_i π_i` for every worker `i`. -/
def AGMarket.workerLE (N : AGMarket I J) (π π' : I → J → ℝ) : Prop :=
  ∀ i, AGPref (N.CW i) (π' i) (π i)

/-- The firms' unanimity order induced by `(⪰^AG_j)_{j ∈ J}`: `π ≤_J π′` iff
`π′_j ⪰^AG_j π_j` for every firm `j`. -/
def AGMarket.firmLE (N : AGMarket I J) (π π' : I → J → ℝ) : Prop :=
  ∀ j, AGPref (N.CF j) (col π' j) (col π j)

/-- A set (as a type `S`) **forms a distributive lattice under the order `r`**: there is a
distributive lattice structure on `S` whose order is exactly `r` (so `r` is a partial order,
and its joins and meets exist and distribute). -/
def FormsDistribLattice (S : Type*) (r : S → S → Prop) : Prop :=
  ∃ L : DistribLattice S, ∀ a b : S, L.le a b ↔ r a b

end StableFairRandom


