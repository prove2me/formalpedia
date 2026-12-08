-- Prove2me | Definitions.hex_bf.hex_e5.Def_GaussFlowTest_Rep
-- name    : GaussFlowTest_Rep
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:20:23.623297+00:00
-- url     : https://prove2.me/theorems/bfe55edc-9ba5-5944-a0dd-9f61ee97fcab
-- title:
--   Continuous unitary representations, fixed-vector projectors, SO(3) rotations about an axis, pairwise SU(2) subgroups of SU(3), Legendre polynomials
-- statement:
--   - `IsContUnitaryRep ρ`: every $\rho(g)$ is unitary and $g\mapsto\rho(g)x$ is continuous.
--   - `fixedSpace ρ S`: the vectors fixed by $\rho(g)$ for all $g\in S$; `projOnto K` its orthogonal projector.
--   - `SO3`, `rotAbout u` (rotations fixing $u$), `SU3`, `pairSU2 a b` (elements of $SU(3)$ fixing the third basis vector).
--   - `IsFinDimDirectSum ρ`: the space is an orthogonal Hilbert direct sum of finite-dimensional invariant subspaces; `IsIrreducibleRep ρ`.
--   - `legendre ℓ` $=(2^\ell\ell!)^{-1}\frac{d^\ell}{dt^\ell}(t^2-1)^\ell$ (D.87), $P_\ell(1)=1$.
--
--   **Formalization Note** $SO(3)$, $SU(3)$ are Mathlib's matrix groups with the matrix topology.
-- source:
--   arXiv:2609.40270v1, Section C 3 b (Eq. (C.10)), p. 16; Lemma D.7 (Eqs. (D.78)-(D.87)), pp. 33-34; Lemma E.12, p. 57

import Mathlib

/-!
# Continuous unitary representations, fixed-vector projectors, Legendre polynomials

Yaghubi Rad, Puig, Hassanandani, Coffman, Eisert, Bravo-Prieto, Mele, arXiv:2609.40270v1,
Section C 3 b (p. 16: "A (unitary) representation of G on V is a continuous homomorphism
h ↦ U_h ∈ U(V)"; (C.10): the Haar average is the projector onto the vectors fixed by every `U_h`),
Lemma D.7 (p. 33: `P_j` projects onto the states unchanged by every rotation about `u_j`; Legendre
polynomial `P_ℓ` normalized by `P_ℓ(1) = 1`, Rodrigues' formula (D.87), p. 33), Lemma E.12 (p. 57).

**Formalization Note.** Continuity of a unitary representation is strong continuity (`g ↦ ρ(g)x`
continuous for each `x`). `SO(3)` and `SU(3)` are Mathlib's `Matrix.specialOrthogonalGroup` and
`Matrix.specialUnitaryGroup` with the subspace topology of matrices.
-/

namespace GaussFlowTest

/-- A continuous unitary representation of the monoid `G` (a matrix group) on the Hilbert space `E`. -/
def IsContUnitaryRep {G E : Type*} [Monoid G] [TopologicalSpace G] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (ρ : G →* (E →L[ℂ] E)) : Prop :=
  (∀ g, ρ g ∈ unitary (E →L[ℂ] E)) ∧ ∀ x : E, Continuous (fun g => ρ g x)

/-- The closed subspace of vectors fixed by every `ρ g`, `g ∈ S`.

**Formalization Note.** The set is a closed subspace; span and closure only package it. -/
noncomputable def fixedSpace {G E : Type*} [Monoid G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ρ : G →* (E →L[ℂ] E)) (S : Set G) : ClosedSubmodule ℂ E :=
  (Submodule.span ℂ {x : E | ∀ g ∈ S, ρ g x = x}).closure

/-- The orthogonal projector onto a closed subspace. -/
noncomputable def projOnto {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (K : ClosedSubmodule ℂ E) : E →L[ℂ] E :=
  (K : Submodule ℂ E).starProjection

/-- `SO(3)`. -/
abbrev SO3 := Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The rotations about the axis `u`: the elements of `SO(3)` fixing `u`. -/
def rotAbout (u : Fin 3 → ℝ) : Set SO3 := {R | (R : Matrix (Fin 3) (Fin 3) ℝ).mulVec u = u}

/-- `SU(3)`. -/
abbrev SU3 := Matrix.specialUnitaryGroup (Fin 3) ℂ

/-- The pairwise `SU(2)` subgroup acting on the coordinates `a, b` of `ℂ³`: the elements of `SU(3)`
fixing the remaining basis vector. -/
def pairSU2 (a b : Fin 3) : Set SU3 :=
  {U | ∀ c, c ≠ a → c ≠ b → (U : Matrix (Fin 3) (Fin 3) ℂ).mulVec (Pi.single c 1) = Pi.single c 1}

/-- `E` is an orthogonal (Hilbert) direct sum of finite-dimensional `ρ`-invariant subspaces. -/
def IsFinDimDirectSum {G E : Type*} [Monoid G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ρ : G →* (E →L[ℂ] E)) : Prop :=
  ∃ (κ : Type) (V : κ → Submodule ℂ E), (∀ i, FiniteDimensional ℂ (V i)) ∧
    (∀ i g, ∀ x ∈ V i, ρ g x ∈ V i) ∧
    OrthogonalFamily ℂ (fun i => V i) (fun i => (V i).subtypeₗᵢ) ∧
    (⨆ i, V i).topologicalClosure = ⊤

/-- `ρ` is irreducible: its only invariant subspaces are `0` and `E` (finite dimension). -/
def IsIrreducibleRep {G E : Type*} [Monoid G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ρ : G →* (E →L[ℂ] E)) : Prop :=
  Nontrivial E ∧ ∀ W : Submodule ℂ E, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤

/-- The Legendre polynomial `P_ℓ(t) = (2^ℓ ℓ!)⁻¹ dˡ/dtˡ (t² − 1)^ℓ` (Rodrigues, (D.87)),
normalized by `P_ℓ(1) = 1`. -/
noncomputable def legendre (l : ℕ) : Polynomial ℝ :=
  Polynomial.C ((2 : ℝ) ^ l * (l.factorial : ℝ))⁻¹ *
    Polynomial.derivative^[l] ((Polynomial.X ^ 2 - 1) ^ l)

end GaussFlowTest


