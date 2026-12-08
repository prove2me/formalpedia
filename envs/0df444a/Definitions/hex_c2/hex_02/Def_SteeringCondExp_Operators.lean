-- Prove2me | Definitions.hex_c2.hex_02.Def_SteeringCondExp_Operators
-- name    : SteeringCondExp_Operators
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:31:03.449098+00:00
-- url     : https://prove2.me/theorems/c202ee37-086c-5d7f-b19d-7b75e34c5c76
-- title:
--   Normal states, ensembles, POVMs, steering (Definition 6), normal conditional expectations, supports, central covers on $B(H)$
-- statement:
--   Let $H$ be a complex Hilbert space and $A,B,M,N\subseteq B(H)$ von Neumann algebras (Mathlib's `VonNeumannAlgebra H`, commutant $M'$). Corners on $pH$ are encoded as sets of operators $x=pxp$ on $H$ with unit $p$.
--
--   1. A **normal positive functional** on $S$: $\varphi(a)=\sum_n\langle\xi_n,a\xi_n\rangle$ on $S$ with $\sum_n\|\xi_n\|^2<\infty$; a **normal state** with unit $u$ has $\varphi(u)=1$; $\varphi\le\psi$ on $S$ iff $\varphi(a)\le\psi(a)$ for $0\le a\in S$; $\omega_\Omega(a)=\langle\Omega,a\Omega\rangle$.
--   2. An **ensemble** on $S$ with average $\omega$: countably many normal positive functionals $\omega_x$ with $\sum_x\omega_x=\omega$ on $S$. A **POVM** in $B$ with unit $u$: $0\le b_x\in B$ with $\sum_xb_x=u$ strongly.
--   3. **Definition 6.** $B$ *steers* $\{\omega_{A,x}\}$ relative to $\omega$ if $\omega_{A,x}(a)=\omega(ab_x)$ ($a\in A$) for a POVM $\{b_x\}\subset B$; $B$ *can steer $A$ relative to $\omega$* if it steers every ensemble on $A$ with average $\omega_A$; relative to $\Omega$ means relative to $\omega_\Omega$.
--   4. A **normal conditional expectation** of $S$ onto $T\subseteq S$: a linear positive normal map $S\to T$ with $E|_T=\mathrm{id}$; normality: $\varphi\circ E$ is normal for every normal positive $\varphi$ on $T$.
--   5. **Factor**: $M\cap M'=\mathbb C1$. **Irreducible subfactor** $N\subset M$: $N'\cap M=\mathbb C1$. $A\vee B=B(H)$: $A'\cap B'=\mathbb C1$.
--   6. $\operatorname{supp}\varphi=1-\sup\{q\in S\text{ projection}:\varphi(q)=0\}$; $\operatorname{supp}E=1-\sup\{q\in S:E(q)=0\}$ (p. 18).
--   7. **Central cover** $z$ of $p$ in $S$: the smallest central projection of $S$ with $zp=p$ (Eq. (34)); "central cover $1$" means the only central projection $f\ge p$ is $1$. **Murray–von Neumann order** $p\lesssim q$ in $S$: $p=v^*v$, $vv^*\le q$ for some $v\in S$. **Cyclic projection** $[S\Omega]$ onto $\overline{S\Omega}$.
--   8. Corners $pSp=\{pxp\}$, cut-downs $eS=\{ea\}$, $Sp=\{ap\}$.
--
--   **Formalization Note** Mathlib has no σ-weak topology; normality is encoded by the vector-sum form of normal positive functionals. Maps and functionals are functions on $B(H)$ constrained only on the relevant algebra.
-- source:
--   arXiv:2608.10783v1, pp. 2-5, 11, 13-14, 18 (Definition 6, p. 13; Eq. (34), p. 14)

import Mathlib

/-!
Von Neumann algebras on a Hilbert space: normal states, ensembles, POVMs, steering
(Definition 6), normal conditional expectations, supports, central covers, the Murray–von
Neumann order, factors, irreducible inclusions and cyclic projections
(van Luijk, Marrakchi, Osborne, Stottmeister, Wilming, arXiv:2608.10783v1, pp. 2-4, 11, 13-14, 18).

Conventions.
* `H` is a complex Hilbert space, `𝔅 = H →L[ℂ] H = B(H)` with Mathlib's Loewner order
  (`0 ≤ x` iff `x` is a positive operator). Von Neumann algebras are Mathlib's
  `VonNeumannAlgebra H`; `M.commutant` is `M′`.
* Several statements of the paper act on corners `pMp`, `eN`, `Ap`, regarded as von Neumann
  algebras on `pH` (resp. `eH`). They are encoded as subsets of `B(H)` whose unit is the
  projection `p` (an operator `x` on `pH` is the operator `x = pxp` on `H`); every predicate
  below is therefore stated for a set `S ⊆ B(H)`, and the unit is passed explicitly where it
  matters.
* Functionals are functions `B(H) → ℂ` whose values matter only on the algebra in question.
  A positive functional `φ` on `S` is **normal** iff `φ(a) = Σ_n ⟨ξ_n, a ξ_n⟩` on `S` for vectors
  with `Σ_n ‖ξ_n‖² < ∞` (the standard characterization of normal positive functionals on a von
  Neumann algebra; Mathlib has no σ-weak topology). Mathlib's inner product is conjugate linear in
  the first slot, so the paper's `⟨Ω, a Ω⟩` is `⟪Ω, a Ω⟫_ℂ`.
* A map `E` between operator algebras is a function `B(H) → B(H)`; only its values on the
  domain matter. Normality of a positive map: `φ ∘ E` is normal for every normal positive `φ`
  (for positive maps this is ultraweak continuity).
* Index sets of ensembles and POVMs are arbitrary countable types (finite or countably infinite,
  pp. 11, 13); sums are unconditional (`HasSum`), for POVMs in the strong operator topology.
-/

namespace SteeringCondExp

open scoped InnerProductSpace ComplexOrder

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The vector state `ω_Ω(a) = ⟨Ω, a Ω⟩` of `Ω ∈ H` (a state when `‖Ω‖ = 1`). -/
def vecState (Ω : H) : (H →L[ℂ] H) → ℂ := fun a => ⟪Ω, a Ω⟫_ℂ

/-- `φ` is a normal positive functional on `S ⊆ B(H)`: on `S` it is `a ↦ Σ_n ⟨ξ_n, a ξ_n⟩` with
`Σ_n ‖ξ_n‖² < ∞`. -/
def IsNormalPosOn (S : Set (H →L[ℂ] H)) (φ : (H →L[ℂ] H) → ℂ) : Prop :=
  ∃ ξ : ℕ → H, Summable (fun n => ‖ξ n‖ ^ 2) ∧
    ∀ a ∈ S, HasSum (fun n => ⟪ξ n, a (ξ n)⟫_ℂ) (φ a)

/-- `φ` is a normal state on `S` with unit `u` (`u = 1` for a von Neumann algebra on `H`,
`u = p` for a corner on `pH`). -/
def IsNormalStateOn (S : Set (H →L[ℂ] H)) (u : H →L[ℂ] H) (φ : (H →L[ℂ] H) → ℂ) : Prop :=
  IsNormalPosOn S φ ∧ φ u = 1

/-- `φ ≤ ψ` as functionals on `S`: `φ(a) ≤ ψ(a)` for every positive `a ∈ S`. -/
def FunLEOn (S : Set (H →L[ℂ] H)) (φ ψ : (H →L[ℂ] H) → ℂ) : Prop :=
  ∀ a ∈ S, 0 ≤ a → φ a ≤ ψ a

/-- An ensemble on `S` with average state `ω` (pp. 3, 11): a countable family of normal positive
functionals `ω_x` on `S` with `Σ_x ω_x = ω` on `S`. -/
def IsEnsembleOn {ι : Type*} (S : Set (H →L[ℂ] H)) (ωx : ι → (H →L[ℂ] H) → ℂ)
    (ω : (H →L[ℂ] H) → ℂ) : Prop :=
  (∀ x, IsNormalPosOn S (ωx x)) ∧ ∀ a ∈ S, HasSum (fun x => ωx x a) (ω a)

/-- A POVM in `B` with unit `u` (p. 13): positive elements `b_x ∈ B` with `Σ_x b_x = u` in the
strong operator topology. -/
def IsPOVM {ι : Type*} (B : Set (H →L[ℂ] H)) (u : H →L[ℂ] H) (b : ι → H →L[ℂ] H) : Prop :=
  (∀ x, b x ∈ B ∧ 0 ≤ b x) ∧ ∀ v : H, HasSum (fun x => b x v) (u v)

/-- Definition 6 (p. 13): `B` steers the ensemble `{ω_{A,x}}` on `A` relative to `ω` (with unit
`u`): there is a POVM `{b_x} ⊂ B` with `ω_{A,x} = ω((·) b_x)|_A` for all `x`. -/
def SteersEnsemble {ι : Type*} (B A : Set (H →L[ℂ] H)) (u : H →L[ℂ] H) (ω : (H →L[ℂ] H) → ℂ)
    (ωx : ι → (H →L[ℂ] H) → ℂ) : Prop :=
  ∃ b : ι → H →L[ℂ] H, IsPOVM B u b ∧ ∀ x, ∀ a ∈ A, ωx x a = ω (a * b x)

/-- Definition 6 (p. 13): `B` can steer `A` relative to `ω` (unit `u`): `B` steers every
(countable) ensemble on `A` whose average state is `ω_A = ω|_A`. Relative to a state vector `Ω`
this is `CanSteer B A 1 (vecState Ω)` (p. 3). -/
def CanSteer (B A : Set (H →L[ℂ] H)) (u : H →L[ℂ] H) (ω : (H →L[ℂ] H) → ℂ) : Prop :=
  ∀ (ι : Type) [Countable ι] (ωx : ι → (H →L[ℂ] H) → ℂ),
    IsEnsembleOn A ωx ω → SteersEnsemble B A u ω ωx

/-- `E` is a normal conditional expectation of `S` onto `T ⊆ S` (pp. 3, 9): on `S` it is a
linear positive normal map into `T` with `E|_T = id` (unital since the unit of `T` is fixed;
by Tomiyama's theorem it then has the bimodule property (2)). -/
def IsNormalCondExp (S T : Set (H →L[ℂ] H)) (E : (H →L[ℂ] H) → (H →L[ℂ] H)) : Prop :=
  (∀ x ∈ S, E x ∈ T) ∧ (∀ x ∈ T, E x = x) ∧
  (∀ x ∈ S, ∀ y ∈ S, E (x + y) = E x + E y) ∧ (∀ (c : ℂ), ∀ x ∈ S, E (c • x) = c • E x) ∧
  (∀ x ∈ S, 0 ≤ x → 0 ≤ E x) ∧
  ∀ φ, IsNormalPosOn T φ → IsNormalPosOn S (φ ∘ E)

/-- A map `E` is faithful on `S`: `x ∈ S`, `x ≥ 0`, `E x = 0` imply `x = 0`. -/
def IsFaithfulOn (S : Set (H →L[ℂ] H)) (E : (H →L[ℂ] H) → (H →L[ℂ] H)) : Prop :=
  ∀ x ∈ S, 0 ≤ x → E x = 0 → x = 0

/-- `M` is a factor: its center `M ∩ M′` is `ℂ 1`. -/
def IsFactor (M : VonNeumannAlgebra H) : Prop :=
  ∀ z ∈ M, z ∈ M.commutant → ∃ c : ℂ, z = c • 1

/-- `N ⊂ M` is an irreducible subfactor inclusion (p. 2): `N ≤ M` and `N′ ∩ M = ℂ 1` (which
forces `N` and `M` to be factors). -/
def IsIrreducibleSubfactor (N M : VonNeumannAlgebra H) : Prop :=
  N ≤ M ∧ ∀ z ∈ M, z ∈ N.commutant → ∃ c : ℂ, z = c • 1

/-- Tomographic completeness `A ∨ B = B(H)` (p. 2): the von Neumann algebra generated by `A` and
`B` is `B(H)`, i.e. (double commutant theorem) `A′ ∩ B′ = ℂ 1`. -/
def GeneratesAll (A B : VonNeumannAlgebra H) : Prop :=
  ∀ z, z ∈ A.commutant → z ∈ B.commutant → ∃ c : ℂ, z = c • 1

/-- The span of the ranges of the projections `q ∈ S` with `null q`. -/
def nullSpan (S : Set (H →L[ℂ] H)) (null : (H →L[ℂ] H) → Prop) : Submodule ℂ H :=
  ⨆ (q : H →L[ℂ] H) (_ : q ∈ S ∧ IsStarProjection q ∧ null q), LinearMap.range (q : H →ₗ[ℂ] H)

/-- The range of the support of a normal positive functional `φ` on the von Neumann algebra `S`:
the orthogonal complement of the span of the ranges of the projections `q ∈ S` with `φ(q) = 0`. -/
def suppSubspace (S : Set (H →L[ℂ] H)) (φ : (H →L[ℂ] H) → ℂ) : Submodule ℂ H :=
  (nullSpan S (fun q => φ q = 0))ᗮ

instance suppSubspace.completeSpace (S : Set (H →L[ℂ] H)) (φ : (H →L[ℂ] H) → ℂ) :
    CompleteSpace (suppSubspace S φ) :=
  (Submodule.isClosed_orthogonal _).completeSpace_coe

/-- The support projection `supp φ = 1 − sup{q ∈ S projection : φ(q) = 0}` of a normal positive
functional on the von Neumann algebra `S` (pp. 3, 11): the smallest projection `p ∈ S` with
`φ(p) = φ(1)`. -/
def supp (S : Set (H →L[ℂ] H)) (φ : (H →L[ℂ] H) → ℂ) : H →L[ℂ] H :=
  (suppSubspace S φ).starProjection

/-- The support `supp E = 1 − sup{q ∈ S projection : E(q) = 0}` of a normal positive map on the
von Neumann algebra `S` (p. 18): the smallest projection `e ∈ S` with `E(1 − e) = 0`. -/
def suppMap (S : Set (H →L[ℂ] H)) (E : (H →L[ℂ] H) → (H →L[ℂ] H)) : H →L[ℂ] H :=
  haveI : CompleteSpace ((nullSpan S (fun q => E q = 0))ᗮ) :=
    (Submodule.isClosed_orthogonal _).completeSpace_coe
  ((nullSpan S (fun q => E q = 0))ᗮ).starProjection

/-- `z` is the central cover of `p` in `S` (Eq. (34), p. 14): the smallest central projection of
`S` dominating `p`. For a von Neumann algebra `N`, "`p` has central cover `1` in `N`" is
`IsCentralCover N p 1`: the only central projection `f ∈ N` with `f ≥ p` is `f = 1` (p. 15). -/
def IsCentralCover (S : Set (H →L[ℂ] H)) (p z : H →L[ℂ] H) : Prop :=
  z ∈ S ∧ (∀ y ∈ S, z * y = y * z) ∧ IsStarProjection z ∧ z * p = p ∧
  ∀ f ∈ S, (∀ y ∈ S, f * y = y * f) → IsStarProjection f → f * p = p → z * f = z

/-- The Murray–von Neumann order `p ≲ q` in `S` (p. 4): `p = v^* v` and `v v^* ≤ q` for some
partial isometry `v ∈ S`. -/
def MvNLe (S : Set (H →L[ℂ] H)) (p q : H →L[ℂ] H) : Prop :=
  ∃ v ∈ S, star v * v = p ∧ q * (v * star v) = v * star v

/-- The closed subspace `closure(S Ω)` (the cyclic subspace of `Ω` for `S`). -/
def cyclicSubspace (S : Set (H →L[ℂ] H)) (Ω : H) : Submodule ℂ H :=
  (Submodule.span ℂ ((fun a : H →L[ℂ] H => a Ω) '' S)).topologicalClosure

instance cyclicSubspace.completeSpace (S : Set (H →L[ℂ] H)) (Ω : H) :
    CompleteSpace (cyclicSubspace S Ω) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The cyclic projection `[S Ω]` onto `closure(S Ω)` (p. 5). -/
def cyclicProj (S : Set (H →L[ℂ] H)) (Ω : H) : H →L[ℂ] H := (cyclicSubspace S Ω).starProjection

/-- The corner `pSp = {p x p : x ∈ S}` (a von Neumann algebra on `pH` when `S` is one and `p ∈ S`
or `p ∈ S′`). -/
def cornerSet (p : H →L[ℂ] H) (S : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H) :=
  (fun x => p * x * p) '' S

/-- The cut-down `eS = {e a : a ∈ S}` (for a projection `e ∈ S′`). -/
def leftCut (e : H →L[ℂ] H) (S : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H) := (fun a => e * a) '' S

/-- The cut-down `Sp = {a p : a ∈ S}` (for a projection `p ∈ S′`). -/
def rightCut (S : Set (H →L[ℂ] H)) (p : H →L[ℂ] H) : Set (H →L[ℂ] H) := (fun a => a * p) '' S

end

end SteeringCondExp


