-- Prove2me | Definitions.hex_db.hex_34.Def_ExactEmbezzlement_Types
-- name    : ExactEmbezzlement_Types
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:23:48.721656+00:00
-- url     : https://prove2.me/theorems/db34e1ee-a63d-5f09-942d-b2a3564f026f
-- title:
--   Finite, semifinite, type III, factors, AFD, Connes invariant and type $\mathrm{III}_\lambda$
-- statement:
--   For a von Neumann algebra $A$ on a Hilbert space $K$:
--
--   1. a projection $q\in A$ is **finite** if every partial isometry $v\in A$ with $v^*v=q$ and $vv^*\le q$ has $vv^*=q$; $A$ is **finite** if every isometry in $A$ is unitary;
--   2. $A$ is **semifinite** if every nonzero projection of $A$ majorizes a nonzero finite projection, and of **type III** if it has no nonzero finite projection;
--   3. $A$ is a **factor** if its centre is $\mathbb C1$;
--   4. $A$ is **approximately finite-dimensional (AFD)** if an increasing sequence of finite-dimensional unital $*$-subalgebras of $A$ has WOT-dense union in $A$;
--   5. **Connes' invariant** is $S(A)=\bigcap_\xi\sigma(\Delta_\xi)$, over the cyclic and separating vectors $\xi$ of $A$; a factor is of **type $\mathrm{III}_\lambda$** ($0<\lambda<1$) if $S(A)=\{0\}\cup\{\lambda^n:n\in\mathbb Z\}$ and of **type $\mathrm{III}_1$** if $S(A)=[0,\infty)$.
--
--   These notions classify the algebras that embezzlement protocols generate (Corollaries 2.13, 4.5, 4.6, Theorems 4.4, 4.9).
--
--   **Formalization Note** Connes defines $S(A)$ as the intersection of $\sigma(\Delta_\phi)$ over faithful normal states $\phi$. For an algebra with a cyclic and separating vector (standard form) the modular operators of faithful normal states are, up to unitary equivalence, those of vector states of cyclic and separating vectors, so the intersection here is Connes' invariant; every algebra the paper classifies has a cyclic and separating vector. For an algebra without one the intersection is over the empty family and the type $\mathrm{III}_\lambda$ predicate is false. The predicates take any set of operators on $K$; for compressed algebras $QNQ$, $K=QH$.
-- source:
--   Harris, Self-testing of exact entanglement embezzlement, arXiv:2605.22713v2, p. 14 (finite), pp. 24-25 (semifinite, type III), pp. 25-28 (factor, AFD, type III_λ)

import Mathlib
import Definitions.hex_07.hex_02.Def_ExactEmbezzlement_Modular

/-!
Type classification of von Neumann algebras used in Harris, arXiv:2605.22713v2 (finite p. 14;
semifinite, type III, central decomposition pp. 24-25; factor, AFD, separable predual, type
`III_λ` pp. 25-28).

The predicates take an arbitrary set `A ⊆ B(K)` of operators on a Hilbert space `K` (in the
paper's uses `A` is a von Neumann algebra on `K`, possibly a compressed algebra `QNQ` on
`K = QH`, whose unit is the identity of `K`). All notions are the standard ones:

* a projection `q ∈ A` is finite if every partial isometry `v ∈ A` with `v^* v = q` and
  `v v^* ≤ q` has `v v^* = q` (Murray–von Neumann: `q ∼ q₀ ≤ q` forces `q₀ = q`);
* `A` is finite if every isometry of `A` is unitary (`1` is a finite projection);
* `A` is semifinite if every non-zero projection of `A` majorizes a non-zero finite projection;
* `A` is of type III if it has no non-zero finite projection;
* `A` is a factor if its centre is `ℂ 1`;
* `A` is approximately finite-dimensional (AFD) if it is the WOT-closure of an increasing union of
  finite-dimensional (unital) `*`-subalgebras;
* type `III_λ`, `0 < λ ≤ 1`, is defined by Connes' invariant
  `S(A) = ⋂ σ(Δ_ϕ)` over the faithful normal states `ϕ`: `S(A) = {0} ∪ λ^ℤ` for `0 < λ < 1`
  and `S(A) = [0, ∞)` for `λ = 1`. For an algebra with a cyclic and separating vector (standard
  form) the faithful normal states are, up to unitary equivalence of their modular operators,
  the vector states of the cyclic and separating vectors, so `S(A)` is the intersection of the
  spectra `σ(Δ_ξ)` over all cyclic and separating vectors `ξ` (not one fixed vector). All type
  `III_λ` algebras in the paper are in standard form; for an algebra without a cyclic and
  separating vector the intersection is over the empty family and the predicate is false.
-/

namespace ExactEmbezzlement

open scoped InnerProductSpace

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- `q` is a projection: `q = q^* = q²`. -/
def IsProj (q : K →L[ℂ] K) : Prop := IsStarProjection q

/-- `q ∈ A` is a finite projection of `A`. -/
def IsFiniteProjIn (A : Set (K →L[ℂ] K)) (q : K →L[ℂ] K) : Prop :=
  ∀ v ∈ A, star v * v = q → q * (v * star v) = v * star v → v * star v = q

/-- `A` is finite: every isometry in `A` is a unitary. -/
def IsFiniteAlg (A : Set (K →L[ℂ] K)) : Prop :=
  ∀ v ∈ A, star v * v = 1 → v * star v = 1

/-- `A` is semifinite: every non-zero projection of `A` majorizes a non-zero finite projection
of `A`. -/
def IsSemifinite (A : Set (K →L[ℂ] K)) : Prop :=
  ∀ p ∈ A, IsProj p → p ≠ 0 →
    ∃ q ∈ A, IsProj q ∧ q ≠ 0 ∧ q * p = q ∧ IsFiniteProjIn A q

/-- `A` is of type III: it has no non-zero finite projection. -/
def IsTypeIII (A : Set (K →L[ℂ] K)) : Prop :=
  ∀ q ∈ A, IsProj q → IsFiniteProjIn A q → q = 0

/-- `A` is a factor: every element of `A` commuting with all of `A` is a scalar multiple of the
identity. -/
def IsFactor (A : Set (K →L[ℂ] K)) : Prop :=
  ∀ Z ∈ A, (∀ X ∈ A, Z * X = X * Z) → ∃ c : ℂ, Z = c • (1 : K →L[ℂ] K)

/-- `X` lies in the weak-operator closure of `D`: every basic WOT-neighbourhood
`{Y : |⟪y_k, (X − Y) x_k⟫| < ε, k = 1..n}` of `X` meets `D`. -/
def InWOTClosure (D : Set (K →L[ℂ] K)) (X : K →L[ℂ] K) : Prop :=
  ∀ (s : Finset (K × K)) (ε : ℝ), 0 < ε →
    ∃ Y ∈ D, ∀ p ∈ s, ‖⟪p.2, (X - Y) p.1⟫_ℂ‖ < ε

/-- `A` is approximately finite-dimensional (AFD): there is an increasing sequence of
finite-dimensional unital `*`-subalgebras `B_n ⊆ A` whose union is WOT-dense in `A`. -/
def IsAFD (A : Set (K →L[ℂ] K)) : Prop :=
  ∃ B : ℕ → StarSubalgebra ℂ (K →L[ℂ] K), Monotone B ∧
    (∀ n, FiniteDimensional ℂ (B n)) ∧ (∀ n, (B n : Set (K →L[ℂ] K)) ⊆ A) ∧
    ∀ X ∈ A, InWOTClosure (⋃ n, (B n : Set (K →L[ℂ] K))) X

/-- Connes' invariant `S(A) = ⋂ σ(Δ_ξ)`, the intersection of the spectra of the modular
operators `Δ_ξ` over all vectors `ξ` that are cyclic and separating for `A`. -/
def connesS (A : Set (K →L[ℂ] K)) : Set ℂ :=
  ⋂ (ξ : K) (_ : Dense ((fun X : K →L[ℂ] K => X ξ) '' A) ∧ ∀ X ∈ A, X ξ = 0 → X = 0),
    graphSpectrum (deltaGraph A ξ)

/-- The value of Connes' invariant for type `III_λ`: `{0} ∪ {λ^n : n ∈ ℤ}` for `0 < λ < 1`,
`[0, ∞)` for `λ = 1` (as subsets of `ℂ`). -/
def connesTarget (lam : ℝ) : Set ℂ :=
  if lam = 1 then (fun r : ℝ => (r : ℂ)) '' Set.Ici 0
  else insert 0 (Set.range fun n : ℤ => ((lam : ℂ) ^ n))

/-- `A` is a factor of type `III_λ` (`0 < λ ≤ 1`): a factor whose Connes invariant is
`{0} ∪ λ^ℤ` (`λ < 1`) or `[0, ∞)` (`λ = 1`). -/
def IsTypeIIIlam (A : Set (K →L[ℂ] K)) (lam : ℝ) : Prop :=
  0 < lam ∧ lam ≤ 1 ∧ IsFactor A ∧ connesS A = connesTarget lam

end ExactEmbezzlement


