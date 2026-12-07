-- Prove2me | Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
-- name    : IntersubjGPT_Measurements
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:49.76057+00:00
-- url     : https://prove2.me/theorems/b9977c0b-43ea-5f31-bd06-28df9732bcc9
-- title:
--   Measurements, joint measurements, coarse-grainings, (complete) α-intersubjectivity and α-sharpness (Definitions 1–3)
-- statement:
--   Fix an **effect space**: a real vector space $V$ with a partial order, a set $\mathcal E\subseteq V$ of **effects** and a unit $u\in V$ (the greatest effect $1_S$). All notions below are defined once over such a space; a GPT system and quantum theory are the two instances used by the mission.
--
--   1. A (finite-outcome) **measurement** with outcome set $X$ (finite) is a family $A=(a_x)_{x\in X}$ of effects with $\sum_x a_x=u$; $M_S(X)$ is the set of all of them.
--   2. $C=(c_{x,y})\in M_S(X\times Y)$ is a **joint measurement** of $A\in M_S(X)$ and $B\in M_S(Y)$ if $\sum_y c_{x,y}=a_x$ and $\sum_x c_{x,y}=b_y$; $\mathrm{JM}(A,B)$ is the set of joint measurements.
--   3. **Definition 1.** For $\alpha\in\mathbb R$, $A$ is **$\alpha$-intersubjective** if every $B=(b_{x,x'})\in\mathrm{JM}(A,A)$ satisfies $$\sum_{x\in X}b_{x,x}\ge\alpha\,1_S;$$ **intersubjective** means $1$-intersubjective.
--   4. $B=(b_y)_{y\in Y}$ is a **coarse-graining** of $A$ if $b_y=\sum_{x\in\pi^{-1}(y)}a_x$ for some map $\pi:X\to Y$.
--   5. **Definition 3.** $A$ is **completely ($\alpha$-)intersubjective** if every coarse-graining of $A$ (over every finite $Y$) is ($\alpha$-)intersubjective.
--   6. **Definition 2.** $A$ is **$\alpha$-sharp** if for all $x\ne x'$ and every effect $b$, $b\le a_x$ and $b\le a_{x'}$ imply $b\le(1-\alpha)1_S$; **sharp** means $1$-sharp. An effect $a$ is **sharp** if the two-outcome measurement $(a,1_S-a)$ is sharp, and $A$ is **elementwise sharp** if every $a_x$ is sharp.
--   7. The **mixture** $\lambda A+(1-\lambda)B$ is $(\lambda a_x+(1-\lambda)b_x)_{x\in X}$.
--
--   These are the notions every statement of the mission is about.
--
--   **Formalization Note** Coarse-grainings range over every finite type $Y$ in `Type` (every finite outcome set is in bijection with one) and every map $\pi$, surjective or not; the coarse-grained family is required to be a measurement, as in the paper.
-- source:
--   Umekawa, Ono, Arai, Intersubjectivity as a principle determining physical observables and non-classicality, arXiv:2603.01575v2, measurements and JM p. 2, Definition 1 p. 2, Definition 2 p. 3, coarse-graining and Definition 3 p. 3, mixture p. 3

import Mathlib

/-!
Finite-outcome measurements, joint measurements, coarse-grainings, (complete) α-intersubjectivity
and α-sharpness (Umekawa, Ono, Arai, *Intersubjectivity as a principle determining physical
observables and non-classicality*, arXiv:2603.01575v2: measurements and joint measurements p. 2,
Definition 1 p. 2, Definition 2 p. 3, coarse-grainings and Definition 3 p. 3, mixtures p. 3).

The definitions are written once over an abstract **effect space**: a real vector space `V`
with a partial order, a distinguished set `Eff ⊆ V` of effects and a unit `u ∈ V` (the
greatest effect `1_S`). The paper's two settings are instances:
* a GPT with state space `S` (`V = S → ℝ` with the pointwise order, `Eff` = the affine maps
  `S → [0,1]`, `u = 1`; see `Definitions.Def_IntersubjGPT_GPTSystem`);
* quantum theory on a complex Hilbert space `H` (`V = H →L[ℂ] H` with the Loewner order,
  `Eff = {b | 0 ≤ b ≤ 1}`, `u = 1`; see `Definitions.Def_IntersubjGPT_Quantum`).
-/

namespace IntersubjGPT

open Finset

section Generic

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [PartialOrder V]

/-- A finite-outcome measurement `A = (a_x)_{x ∈ X}` (p. 2): every `a_x` is an effect and
`Σ_x a_x = u` (`= 1_S`). -/
def IsMeasurement (Eff : Set V) (u : V) {X : Type*} [Fintype X] (A : X → V) : Prop :=
  (∀ x, A x ∈ Eff) ∧ ∑ x, A x = u

/-- `M_S(X)`: the set of all measurements with the finite outcome set `X` (p. 2). -/
def Meas (Eff : Set V) (u : V) (X : Type*) [Fintype X] : Set (X → V) :=
  {A | IsMeasurement Eff u A}

/-- `JM(A, B)` (p. 2): the measurements `C = (c_{x,y})_{(x,y) ∈ X × Y}` whose marginals
reproduce `A` and `B`: `Σ_y c_{x,y} = a_x` for all `x` and `Σ_x c_{x,y} = b_y` for all `y`. -/
def JM (Eff : Set V) (u : V) {X Y : Type*} [Fintype X] [Fintype Y] (A : X → V) (B : Y → V) :
    Set (X × Y → V) :=
  {C | IsMeasurement Eff u C ∧ (∀ x, ∑ y, C (x, y) = A x) ∧ ∀ y, ∑ x, C (x, y) = B y}

/-- Definition 1 (p. 2): `A` is **α-intersubjective** (`α ∈ ℝ`) if every
`B = (b_{x,x'}) ∈ JM(A, A)` satisfies `Σ_x b_{x,x} ≥ α 1_S`. -/
def IsAlphaIntersubjective (Eff : Set V) (u : V) (α : ℝ) {X : Type*} [Fintype X]
    (A : X → V) : Prop :=
  ∀ B ∈ JM Eff u A A, α • u ≤ ∑ x, B (x, x)

/-- Definition 1 (p. 2): `A` is **intersubjective** if it is `1`-intersubjective. -/
def IsIntersubjective (Eff : Set V) (u : V) {X : Type*} [Fintype X] (A : X → V) : Prop :=
  IsAlphaIntersubjective Eff u 1 A

/-- Coarse-graining (p. 3): `B = (b_y)_{y ∈ Y}` is a coarse-graining of `A = (a_x)_{x ∈ X}` if
there is a map `π : X → Y` (arbitrary, not necessarily surjective) with
`Σ_{x ∈ π⁻¹({y})} a_x = b_y` for all `y ∈ Y`. -/
def IsCoarseGraining {X Y : Type*} [Fintype X] [DecidableEq Y] (A : X → V) (B : Y → V) :
    Prop :=
  ∃ π : X → Y, ∀ y, ∑ x ∈ univ.filter (fun x => π x = y), A x = B y

/-- Definition 3 (p. 3): `A` is **completely α-intersubjective** if every coarse-graining of
`A` — every measurement `B ∈ M_S(Y)` over any finite outcome set `Y` that is a coarse-graining of
`A` — is α-intersubjective. -/
def IsCompletelyAlphaIntersubjective (Eff : Set V) (u : V) (α : ℝ) {X : Type*} [Fintype X]
    (A : X → V) : Prop :=
  ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (B : Y → V),
    B ∈ Meas Eff u Y → IsCoarseGraining A B → IsAlphaIntersubjective Eff u α B

/-- Definition 3 (p. 3): `A` is **completely intersubjective** if it is completely
`1`-intersubjective. -/
def IsCompletelyIntersubjective (Eff : Set V) (u : V) {X : Type*} [Fintype X] (A : X → V) :
    Prop :=
  IsCompletelyAlphaIntersubjective Eff u 1 A

/-- Definition 2 (p. 3): `A` is **α-sharp** if for all `x ≠ x'` and every effect `b`,
`b ≤ a_x` and `b ≤ a_{x'}` imply `b ≤ (1 - α) 1_S`. -/
def IsAlphaSharp (Eff : Set V) (u : V) (α : ℝ) {X : Type*} (A : X → V) : Prop :=
  ∀ x x', x ≠ x' → ∀ b ∈ Eff, b ≤ A x → b ≤ A x' → b ≤ (1 - α) • u

/-- Definition 2 (p. 3): `A` is **sharp** if it is `1`-sharp. -/
def IsSharp (Eff : Set V) (u : V) {X : Type*} (A : X → V) : Prop :=
  IsAlphaSharp Eff u 1 A

/-- p. 3: an effect `a` is **sharp** if the two-outcome measurement `(a, 1_S - a)` is sharp
(Gudder's definition). -/
def IsSharpEffect (Eff : Set V) (u : V) (a : V) : Prop :=
  IsSharp Eff u ![a, u - a]

/-- p. 3: `A = (a_x)` is **elementwise sharp** if every `a_x` is a sharp effect. -/
def IsElementwiseSharp (Eff : Set V) (u : V) {X : Type*} (A : X → V) : Prop :=
  ∀ x, IsSharpEffect Eff u (A x)

/-- The probabilistic mixture `t A + (1 - t) B := (t a_x + (1 - t) b_x)_{x ∈ X}` (p. 3). -/
def mixture (t : ℝ) {X : Type*} (A B : X → V) : X → V :=
  fun x => t • A x + (1 - t) • B x

end Generic

end IntersubjGPT


