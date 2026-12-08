-- Prove2me | Definitions.hex_01.hex_c3.Def_SteeringCondExp_JBWStar
-- name    : SteeringCondExp_JBWStar
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:31:04.008105+00:00
-- url     : https://prove2.me/theorems/01c3f86d-d321-586c-9540-db27b3124e1d
-- title:
--   JBW*-algebras, normal unital positive maps, multiplicative domains, corners, self-polar forms and Petz duals (Sec. 2)
-- statement:
--   A **JBW\*-algebra** (Sec. 2.1, [58]) is a complex Banach space $M$ with a conjugate-linear involution $*$, a bilinear commutative Jordan product $a\circ b$ with unit $1$, $(a\circ b)^*=a^*\circ b^*$, the Jordan identity on self-adjoint elements, the JB\*-norm axioms $\|a\circ b\|\le\|a\|\|b\|$, $\|a^*\|=\|a\|$, $\|\{a\,a^*\,a\}\|=\|a\|^3$ (with $\{abc\}=(a\circ b)\circ c+a\circ(b\circ c)-(a\circ c)\circ b$), and a separable Banach **predual** $M_*$: a closed subspace of the dual such that $M\to(M_*)^*$, $a\mapsto(f\mapsto f(a))$, is a bijective isometry. The ultraweak topology is $\sigma(M,M_*)$.
--
--   1. $x\ge0$ iff $x=b\circ b$ for a self-adjoint $b$; $[0,1]_M=\{x:0\le x\le1\}$; a projection is $e=e^*=e\circ e$.
--   2. A functional is **normal** if it lies in $M_*$, **positive** if $f(x)\ge0$ for $x\ge0$; a **normal state** has $f(1)=1$; $f\le g$ iff $g-f$ is positive; **faithful** means $x\ge0,f(x)=0\Rightarrow x=0$. The **support** of a normal state $\omega$ is the smallest projection $e$ with $\omega(e)=1$.
--   3. A linear map $\alpha:N\to M$ is **normal** if $f\circ\alpha\in N_*$ for all $f\in M_*$, **unital**, **positive**, **faithful**, **state preserving** $\alpha:(N,\varphi)\to(M,\omega)$ if $\omega\circ\alpha=\varphi$; a **J\*-homomorphism** preserves $\circ$ and $*$.
--   4. $\mathrm{MD}(\alpha)=\{a:\alpha(a\circ a^*)=\alpha(a)\circ\alpha(a^*)\}$; a **JBW\*-subalgebra** with unit $u$ is a subspace containing $u$, closed under $*$ and $\circ$, and ultraweakly closed.
--   5. The **cut-down** $P_e(x)=\{e\,x\,e\}$ and the **corner** $eMe=P_e(M)$ (p. 11). A (normal) **conditional expectation** of $S$ ($=M$ or a corner with unit $u$) onto $L\subseteq S$ is a normal unital positive map $S\to L$ with $E|_L=\mathrm{id}$ (p. 9).
--   6. An **ensemble** with average $\omega$ is a countable family of normal positive functionals with $\sum_x\omega_x=\omega$ (p. 11).
--   7. A **self-polar form** (p. 9) is a positive sesquilinear form $s$ with $\Gamma_s(x)=s(x,\cdot)\in M_*$, (i) $s(x,y)\ge0$ for $x,y\ge0$ and (ii) $\Gamma_s([0,1])=[0,\Gamma_s(1)]$; $s_\omega$ is the one with $\Gamma_s(1)=\omega$. $\beta$ is the **Petz dual** of $\alpha:(N,\varphi)\to(M,\omega)$ if $s_\omega(x,\alpha(y))=s_\varphi(\beta(x),y)$ (Eq. (20)).
--   8. A **von Neumann algebra** among JBW\*-algebras is one whose Jordan product is $\frac12(ab+ba)$ for a C\*-algebra structure on the same Banach \*-space; **complete positivity** is positivity of all matrix amplifications.
--
--   **Formalization Note** Functionals are functions $M\to\mathbb C$. The existence and uniqueness of $s_\omega$ for every normal state ([63, 64]) is quoted by the paper and not assumed anywhere: the Petz-dual relation is a predicate asserting that self-polar forms satisfying (20) exist. The paper's standing restriction to separable preduals (p. 8) is part of the structure.
-- source:
--   arXiv:2608.10783v1, Sec. 2.1-2.2, pp. 8-11 (JBW*-algebras p. 8, MD(α) p. 8, conditional expectations and self-polar forms p. 9, Petz dual p. 10, corners and ensembles p. 11)

import Mathlib

/-!
JBW*-algebras, normal unital positive maps, multiplicative domains, support corners,
conditional expectations, ensembles, self-polar forms and Petz duals
(van Luijk, Marrakchi, Osborne, Stottmeister, Wilming, arXiv:2608.10783v1, Section 2,
pp. 8-11; JBW*-algebras after Hanche-Olsen–Størmer [58] and Wright [59]).

Conventions.
* A JBW*-algebra is a complex Banach space with a conjugate-linear involution `star`
  (Mathlib's `StarAddMonoid` + `StarModule ℂ`), a bilinear commutative Jordan product `jmul`
  with unit `jone`, `(a ∘ b)^* = a^* ∘ b^*`, the Jordan identity on self-adjoint elements
  (p. 8), the JB*-norm axioms `‖a ∘ b‖ ≤ ‖a‖‖b‖`, `‖a^*‖ = ‖a‖`, `‖{a a^* a}‖ = ‖a‖³`, and a
  Banach predual. The predual is recorded as a closed subspace `predual` of the Banach dual
  `A →L[ℂ] ℂ` for which the evaluation map `A → predual^*` is a bijective isometry (so `A` is the
  dual of `predual`); by uniqueness of the predual this is the predual of [58, 4.4]. The paper's
  standing restriction to separable preduals (p. 8) is part of the structure.
* The ultraweak topology is the weak* topology `σ(A, predual)`. A functional is normal when it
  belongs to the predual; a linear map `α` is normal when `f ∘ α` is normal for every normal `f`
  (a bounded map is weak*-continuous iff its adjoint preserves the preduals).
* `x ≥ 0` iff `x = b ∘ b` for a self-adjoint `b` (p. 8); `x ≤ y` iff `y - x ≥ 0`.
* Functionals are plain functions `A → ℂ`; positivity of a functional is `0 ≤ f x` in `ℂ`'s
  `ComplexOrder` for every `x ≥ 0`.
* The cut-down `P_e(x) = {e x e}` uses the Jordan triple product
  `{abc} = (a ∘ b) ∘ c + a ∘ (b ∘ c) − (a ∘ c) ∘ b` (p. 8); the corner `eAe` is its range (p. 11).
* A von Neumann algebra is a JBW*-algebra whose Jordan product is `½(ab + ba)` for an associative
  C*-algebra product on the same Banach *-space (`IsWStar`): a C*-algebra with a predual
  (a W*-algebra, which by Sakai's theorem is a von Neumann algebra).
-/

namespace SteeringCondExp

open scoped ComplexOrder Topology

/-- A JBW*-algebra with separable predual (p. 8, [58]). -/
class JBWStarAlgebra (A : Type*) [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
    [StarAddMonoid A] [StarModule ℂ A] where
  /-- the Jordan product `a ∘ b`, complex bilinear -/
  jmul : A →ₗ[ℂ] A →ₗ[ℂ] A
  /-- the unit -/
  jone : A
  /-- `a ∘ b = b ∘ a` -/
  jmul_comm : ∀ a b : A, jmul a b = jmul b a
  /-- `a ∘ 1 = a` -/
  jmul_jone : ∀ a : A, jmul a jone = a
  /-- `(a ∘ b)^* = a^* ∘ b^*` -/
  star_jmul : ∀ a b : A, star (jmul a b) = jmul (star a) (star b)
  /-- the Jordan identity `a ∘ (b ∘ a²) = (a ∘ b) ∘ a²` on self-adjoint `a, b` (p. 8) -/
  jordan : ∀ a b : A, IsSelfAdjoint a → IsSelfAdjoint b →
    jmul a (jmul b (jmul a a)) = jmul (jmul a b) (jmul a a)
  /-- `‖a ∘ b‖ ≤ ‖a‖ ‖b‖` -/
  norm_jmul_le : ∀ a b : A, ‖jmul a b‖ ≤ ‖a‖ * ‖b‖
  /-- `‖a^*‖ = ‖a‖` -/
  norm_star : ∀ a : A, ‖star a‖ = ‖a‖
  /-- the JB*-identity `‖{a a^* a}‖ = ‖a‖³` -/
  norm_triple : ∀ a : A, ‖jmul (jmul a (star a)) a + jmul a (jmul (star a) a)
      - jmul (jmul a a) (star a)‖ = ‖a‖ ^ 3
  /-- the predual `A_*`, a subspace of the Banach dual -/
  predual : Submodule ℂ (A →L[ℂ] ℂ)
  /-- the predual is norm closed (a Banach space) -/
  predual_closed : IsClosed (predual : Set (A →L[ℂ] ℂ))
  /-- standing assumption (p. 8): the predual is separable -/
  predual_separable : TopologicalSpace.SeparableSpace predual
  /-- `A = (A_*)^*`: evaluation `a ↦ (f ↦ f a)` is a bijection `A → (A_*)^*` -/
  eval_bijective : Function.Bijective
    (fun a : A => (ContinuousLinearMap.apply ℂ ℂ a).comp predual.subtypeL)
  /-- ... and an isometry: `‖a‖ = sup {‖f a‖ : f ∈ A_*, ‖f‖ ≤ 1}` -/
  eval_isometry : ∀ a : A,
    IsLUB {r : ℝ | ∃ f ∈ predual, ‖f‖ ≤ 1 ∧ r = ‖f a‖} ‖a‖

open JBWStarAlgebra

section Basic

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
  [StarAddMonoid A] [StarModule ℂ A] [JBWStarAlgebra A]

/-- The Jordan triple product `{abc} = (a ∘ b) ∘ c + a ∘ (b ∘ c) − (a ∘ c) ∘ b` (p. 8). -/
def triple (a b c : A) : A := jmul (jmul a b) c + jmul a (jmul b c) - jmul (jmul a c) b

/-- `x ≥ 0`: `x = b ∘ b` for a self-adjoint `b` (p. 8). -/
def IsPosElem (x : A) : Prop := ∃ b : A, IsSelfAdjoint b ∧ x = jmul b b

/-- `x ≤ y` iff `y - x ≥ 0`. -/
def JLe (x y : A) : Prop := IsPosElem (y - x)

/-- The order interval `[0, 1]_A = {x : 0 ≤ x ≤ 1}`. -/
def unitInterval (A : Type*) [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
    [StarAddMonoid A] [StarModule ℂ A] [JBWStarAlgebra A] : Set A :=
  {x | IsPosElem x ∧ JLe x jone}

/-- `e` is a projection: `e = e^*` and `e ∘ e = e`. -/
def IsProj (e : A) : Prop := IsSelfAdjoint e ∧ jmul e e = e

/-- The weak* (ultraweak) topology `σ(A, A_*)` (p. 8). -/
noncomputable def wstarTopology (A : Type*) [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
    [StarAddMonoid A] [StarModule ℂ A] [JBWStarAlgebra A] : TopologicalSpace A :=
  TopologicalSpace.induced
    (fun a (f : (predual : Submodule ℂ (A →L[ℂ] ℂ))) => (f : A →L[ℂ] ℂ) a) inferInstance

/-- A JBW*-subalgebra with unit `u`: a complex subspace containing `u`, closed under `star` and
the Jordan product, and ultraweakly closed (p. 8). For `u = 1` this is a JBW*-subalgebra of `A`;
for `u = e` a projection and `S ⊆ eAe` it is a JBW*-subalgebra of the corner `eAe`. -/
structure IsJBWSubalgebra (S : Set A) (u : A) : Prop where
  unit_mem : u ∈ S
  zero_mem : (0 : A) ∈ S
  add_mem : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S
  smul_mem : ∀ (c : ℂ), ∀ x ∈ S, c • x ∈ S
  star_mem : ∀ x ∈ S, star x ∈ S
  jmul_mem : ∀ x ∈ S, ∀ y ∈ S, jmul x y ∈ S
  wstar_closed : IsClosed[wstarTopology A] S

/-- A functional `f : A → ℂ` is normal: it is (the function of) an element of the predual. -/
def IsNormalFun (f : A → ℂ) : Prop :=
  ∃ g ∈ (predual : Submodule ℂ (A →L[ℂ] ℂ)), ∀ x, g x = f x

/-- A functional is positive: `0 ≤ f x` for every `x ≥ 0`. -/
def IsPosFun (f : A → ℂ) : Prop := ∀ x, IsPosElem x → 0 ≤ f x

/-- A normal positive functional, `0 ≤ f ∈ A_*`. -/
def IsNormalPosFun (f : A → ℂ) : Prop := IsNormalFun f ∧ IsPosFun f

/-- A normal state: a normal positive functional with `f(1) = 1`. -/
def IsNormalState (f : A → ℂ) : Prop := IsNormalPosFun f ∧ f jone = 1

/-- The order of functionals: `f ≤ g` iff `g - f` is positive. -/
def FunLE (f g : A → ℂ) : Prop := IsPosFun (g - f)

/-- A faithful functional: `x ≥ 0`, `f x = 0` imply `x = 0`. -/
def IsFaithfulFun (f : A → ℂ) : Prop := ∀ x, IsPosElem x → f x = 0 → x = 0

/-- `e` is the support projection of the normal state `ω`: the smallest projection `e` with
`ω(e) = 1`. (It exists and is unique for every normal state [58, 4.5].) -/
def IsSupportOf (ω : A → ℂ) (e : A) : Prop :=
  IsProj e ∧ ω e = 1 ∧ ∀ q, IsProj q → ω q = 1 → JLe e q

/-- The cut-down `P_e(x) = {e x e}` onto the corner `eAe` (p. 11). -/
def cutDown (e x : A) : A := triple e x e

/-- The corner `eAe = {{e x e} : x ∈ A}` (p. 11). -/
def corner (e : A) : Set A := Set.range (cutDown e)

/-- An ensemble on `A` with average state `ω` (Sec. 2.2, p. 11): a countable family of normal
positive functionals `ω_x` with `Σ_x ω_x = ω` (pointwise; for positive normal functionals this
is the same as convergence in the norm of `A_*`). -/
def IsEnsembleFor {ι : Type*} (φ : ι → A → ℂ) (ω : A → ℂ) : Prop :=
  (∀ i, IsNormalPosFun (φ i)) ∧ ∀ a, HasSum (fun i => φ i a) (ω a)

/-- A self-polar form on `A` (p. 9, after Woronowicz [63]): a sesquilinear form
`s : A × A → ℂ` (conjugate linear in the first argument) which is positive (`s(x, x) ≥ 0`) and
normal (`Γ_s(x) = s(x, ·) ∈ A_*`), with (i) `s(x, y) ≥ 0` for `x, y ≥ 0` and
(ii) `Γ_s([0, 1]) = [0, Γ_s(1)]`, where `[0, φ] = {ψ ∈ A_* : 0 ≤ ψ ≤ φ}`. -/
def IsSelfPolar (s : A →ₗ⋆[ℂ] A →ₗ[ℂ] ℂ) : Prop :=
  (∀ x, 0 ≤ s x x) ∧ (∀ x, IsNormalFun (s x)) ∧
  (∀ x y, IsPosElem x → IsPosElem y → 0 ≤ s x y) ∧
  ∀ f : A → ℂ, (IsNormalPosFun f ∧ FunLE f (s jone)) ↔
    ∃ x ∈ unitInterval A, ∀ y, s x y = f y

/-- `s` is the self-polar form `s_ω` of the normal state `ω`: `Γ_s(1) = ω` (p. 10; existence and
uniqueness for every normal state are [63, 64]). -/
def IsSelfPolarFor (ω : A → ℂ) (s : A →ₗ⋆[ℂ] A →ₗ[ℂ] ℂ) : Prop :=
  IsSelfPolar s ∧ ∀ y, s jone y = ω y

end Basic

section Maps

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N] [CompleteSpace N]
  [StarAddMonoid N] [StarModule ℂ N] [JBWStarAlgebra N]
  {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]
  [StarAddMonoid M] [StarModule ℂ M] [JBWStarAlgebra M]

/-- `α` is positive: `x ≥ 0 ⇒ α x ≥ 0`. -/
def IsPositiveMap (α : N →ₗ[ℂ] M) : Prop := ∀ x, IsPosElem x → IsPosElem (α x)

/-- `α` is unital: `α 1 = 1`. -/
def IsUnitalMap (α : N →ₗ[ℂ] M) : Prop := α jone = jone

/-- `α` is normal (ultraweakly continuous): `f ∘ α ∈ N_*` for every `f ∈ M_*`. -/
def IsNormalMap (α : N →ₗ[ℂ] M) : Prop := ∀ f : M → ℂ, IsNormalFun f → IsNormalFun (f ∘ α)

/-- `α` is a normal unital positive map (p. 8). -/
def IsNUP (α : N →ₗ[ℂ] M) : Prop := IsNormalMap α ∧ IsUnitalMap α ∧ IsPositiveMap α

/-- `α` is faithful: `x ≥ 0`, `α x = 0` imply `x = 0`. -/
def IsFaithfulMap (α : N →ₗ[ℂ] M) : Prop := ∀ x, IsPosElem x → α x = 0 → x = 0

/-- `α` is state preserving, `α : (N, ϕ) → (M, ω)`: `ϕ = ω ∘ α`. -/
def IsStatePreserving (α : N →ₗ[ℂ] M) (ϕ : N → ℂ) (ω : M → ℂ) : Prop := ∀ y, ω (α y) = ϕ y

/-- `α` is a J*-homomorphism: a `star`-preserving Jordan homomorphism (p. 8). -/
def IsJStarHom (α : N →ₗ[ℂ] M) : Prop :=
  (∀ a b, α (jmul a b) = jmul (α a) (α b)) ∧ ∀ a, α (star a) = star (α a)

/-- The multiplicative domain `MD(α) = {a : α(a ∘ a^*) = α(a) ∘ α(a^*)}`, the elements for which
the Jordan–Schwarz inequality (10) is an equality (Lemma 1, p. 8). -/
def MD (α : N →ₗ[ℂ] M) : Set N := {a | α (jmul a (star a)) = jmul (α a) (α (star a))}

/-- `β : (M, ω) → (N, ϕ)` is the Petz dual of `α : (N, ϕ) → (M, ω)` (Eqs. (18), (20), p. 10):
`s_ω(x, α(y)) = s_ϕ(β(x), y)` for all `x ∈ M`, `y ∈ N`, where `s_ω`, `s_ϕ` are the self-polar
forms of `ω` and `ϕ`. -/
def IsPetzDual (α : N →ₗ[ℂ] M) (β : M →ₗ[ℂ] N) (ϕ : N → ℂ) (ω : M → ℂ) : Prop :=
  ∃ (sω : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ) (sϕ : N →ₗ⋆[ℂ] N →ₗ[ℂ] ℂ),
    IsSelfPolarFor ω sω ∧ IsSelfPolarFor ϕ sϕ ∧ ∀ x y, sω x (α y) = sϕ (β x) y

end Maps

section CondExp

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]
  [StarAddMonoid M] [StarModule ℂ M] [JBWStarAlgebra M]

/-- `E` is a normal conditional expectation of `S` onto `L ⊆ S`, where `S` is `M` (with `u = 1`)
or a corner `eMe` (with unit `u = e`) (p. 9): on `S` the map `E` is a normal unital positive map
into `L` with `E|_L = id`. Normality on `S` means that `f ∘ E` agrees on `S` with a normal
functional for every normal `f` (the predual of a corner consists of the restrictions). -/
def IsCondExpOnto (S L : Set M) (u : M) (E : M →ₗ[ℂ] M) : Prop :=
  (∀ x ∈ S, E x ∈ L) ∧ (∀ x ∈ L, E x = x) ∧ E u = u ∧
  (∀ x ∈ S, IsPosElem x → IsPosElem (E x)) ∧
  ∀ f : M → ℂ, IsNormalFun f → ∃ g : M → ℂ, IsNormalFun g ∧ ∀ x ∈ S, g x = f (E x)

end CondExp

section WStar

/-- The JBW*-algebra `A` is a von Neumann algebra: its Jordan product is the symmetrized product
`a ∘ b = ½(ab + ba)` of the C*-algebra structure on the same Banach *-space (p. 8). Together with
the predual this makes `A` a W*-algebra, i.e. (Sakai) a von Neumann algebra. -/
def IsWStar (A : Type*) [CStarAlgebra A] [JBWStarAlgebra A] : Prop :=
  ∀ a b : A, jmul a b = (1 / 2 : ℂ) • (a * b + b * a)

/-- Complete positivity of a linear map between C*-algebras: for every `n`, positive matrices
`X = Y^* Y ∈ M_n(N)` are mapped entrywise to positive matrices `Z^* Z ∈ M_n(M)`. -/
def IsCP {N M : Type*} [CStarAlgebra N] [CStarAlgebra M] (α : N →ₗ[ℂ] M) : Prop :=
  ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) N), (∃ Y : Matrix (Fin n) (Fin n) N, X = Y.conjTranspose * Y) →
    ∃ Z : Matrix (Fin n) (Fin n) M, X.map α = Z.conjTranspose * Z

end WStar

end SteeringCondExp


