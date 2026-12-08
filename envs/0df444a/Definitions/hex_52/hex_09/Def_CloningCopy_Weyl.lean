-- Prove2me | Definitions.hex_52.hex_09.Def_CloningCopy_Weyl
-- name    : CloningCopy_Weyl
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:20:24.499659+00:00
-- url     : https://prove2.me/theorems/520948a8-ccc6-5d4d-a534-6d209e04d652
-- title:
--   Weyl modules $V^d_\kappa$ of staircases, isometric intertwiners, $c^\mu_{\lambda,\nu}$, $P^{d,l}_\kappa$, $Q_{\kappa,q}$, $E^{i,j}_\kappa$, $B_q$, $\|\cdot\|_{HS}$ (Sec. S1, Table S1)
-- statement:
--   A **length-$d$ staircase** is $\kappa=(\kappa_1\ge\dots\ge\kappa_d)\in\mathbb Z^d$ (Definition S5), $|\kappa|=\sum_i\kappa_i$; entries may be negative. The **Weyl module** $V^d_\kappa$ is the irreducible unitary representation $\varphi_\kappa$ of $\mathrm U(d)$ with highest weight $\kappa$: with $m(\kappa)=\max_i\max(0,-\kappa_i)$, it is the Schur module $\mathbb S_{\kappa+m\mathbf 1}(\mathbb C^d)$ with $\varphi_\kappa(A)=\det(A)^{-m(\kappa)}\,A^{\otimes}|_{\mathbb S_{\kappa+m\mathbf1}}$; the central element $zI$ acts by $z^{|\kappa|}$ (Eq. (S4)). A partition with at most $d$ rows is read as a length-$d$ staircase by appending zeros.
--
--   * An **isometric $\mathrm U(d)$-intertwiner** $U:V^d_\mu\to V^d_\lambda\otimes V^d_\nu$ satisfies $U^\dagger U=I$ and $U\varphi_\mu(g)=(\varphi_\lambda(g)\otimes\varphi_\nu(g))U$ for all $g\in\mathrm U(d)$ (Definition S4).
--   * $c^\mu_{\lambda,\nu}$ is the multiplicity of $V^d_\mu$ in $V^d_\lambda\otimes V^d_\nu$ (Eq. (S8)), i.e. $\dim\mathrm{Hom}_{\mathrm U(d)}(V^d_\mu,V^d_\lambda\otimes V^d_\nu)$.
--   * $P^{d,l}_\kappa$ is the orthogonal projector onto the $V^l$-subspace: the vectors fixed by every $I_l\oplus W$, $W\in\mathrm U(d-l)$ (for a partition with at most $l$ rows this is the span of the GT basis vectors whose rows $l+1,\dots,d$ are $\kappa$ padded with zeros, convention (S91)).
--   * $Q_{\kappa,q}$ is the orthogonal projector onto the weight-$q$ subspace $\{v:\varphi_\kappa(I_{d-1}\oplus z)v=z^qv\ \forall |z|=1\}$ (Eq. (S111)), $q\in\mathbb Z$.
--   * $E^{i,j}_\kappa=\frac{d}{dt}\varphi_\kappa(I+t|i\rangle\langle j|)\big|_{t=0}$ is the infinitesimal action of the matrix unit $|i\rangle\langle j|\in\mathfrak{gl}_d(\mathbb C)$ (Table S1, Eq. (S127)).
--   * $B_q=(Q_{\lambda,0}\otimes Q_{\nu,q})\,U\,Q_{\mu,q}$ (Eqs. (S114), (S116)) and $\|A\|_{HS}^2=\operatorname{Tr}(A^\dagger A)$.
--
--   **Formalization Note** `WeylModule κ` is `EuclideanSpace ℂ (SchurIndex (shape κ) d)`: coordinates of the published `schurModule (shape κ) d` in its orthonormal basis `schurBasis`, so that Mathlib's inner product on tensor products applies; every statement quantifies over all isometric intertwiners and is invariant under this choice. Indices are 0-based: the paper's $E^{d,i}$ is `glAction ν ⟨d-1,_⟩ i` with `i.val < d-1`. $\varphi_\kappa$ is defined on all matrices; only unitaries and the curve $I+t|i\rangle\langle j|$ near $t=0$ (invertible) are used. `hsNormSq` is the real part of the trace (it is real). The definition of $c^\mu_{\lambda,\nu}$ as a Hom-dimension equals the multiplicity by Schur's lemma (Lemma S1).
-- source:
--   Jeon, Sohn, Oh, Optimal copy complexity of quantum state cloning, arXiv:2608.24484v1, Supplemental Material, Definitions S1-S6 and Eqs. (S1)-(S9), pp. 1-3; Table S1 and Eqs. (S91), (S111), (S114), (S116), (S127), pp. 12-16

import Mathlib
import Definitions.hex_44.hex_fc.Def_MixedCloning_Optimal_Schur

noncomputable section

namespace CloningCopy

open Matrix MixedCloning.Optimal
open scoped TensorProduct InnerProductSpace

attribute [local instance] Classical.propDecidable

/-! # Weyl modules of `U(d)` for staircases, intertwiners, GT-adapted projectors, the `gl_d` action

Jeon–Sohn–Oh, *Optimal copy complexity of quantum state cloning*, arXiv:2608.24484v1,
Supplemental Material, Section S1 (Definitions S1–S6, Eqs. (S1)–(S9), PDF 7–9) and the notation
of Section S5 (Table S1, Eqs. (S91), (S111), (S114), (S116), (S127), PDF 18–22).

Every irrep of `U(d)` is a Weyl module `V^d_κ` labelled by a length-`d` staircase `κ`
(a non-increasing integer tuple; entries may be negative). Model: with the twist
`m(κ) = max_i max(0, −κ_i)`, the shifted tuple `κ + m·1` is a partition with at most `d` rows,
and `V^d_κ` is the published Schur module of that shape (image of the Young symmetrizer in the
cell-indexed tensor power of `ℂ^d`, with the inherited inner product) on which `A ∈ GL_d`
acts by `det(A)^{-m} · A^{⊗ cells}` (restricted). Central elements `z I` act by `z^{|κ|}` (Eq. (S4)). -/

/-- Definition S5 (PDF 8): a length-`d` staircase, `κ_1 ≥ ⋯ ≥ κ_d` in `ℤ` (0-based entries). -/
abbrev Staircase (d : ℕ) := {κ : Fin d → ℤ // Antitone κ}

/-- `|κ| = Σ_i κ_i` (Definition S5). -/
def size {d : ℕ} (κ : Staircase d) : ℤ := ∑ i, κ.1 i

/-- The first entry `κ_1` (the first row); `0` for `d = 0`. -/
def firstRow {d : ℕ} (κ : Staircase d) : ℤ := if h : 0 < d then κ.1 ⟨0, h⟩ else 0

/-- The determinant twist `m(κ) = max_i max(0, −κ_i)` making `κ + m·1` a partition. -/
def twist {d : ℕ} (κ : Staircase d) : ℕ := Finset.univ.sup fun i => (-κ.1 i).toNat

/-- The shifted rows `κ_i + m(κ) ≥ 0`. -/
def shiftedRows {d : ℕ} (κ : Staircase d) : Fin d → ℕ := fun i => (κ.1 i + twist κ).toNat

lemma shiftedRows_antitone {d : ℕ} (κ : Staircase d) : Antitone (shiftedRows κ) := by
  intro i j h
  have := κ.2 h
  unfold shiftedRows
  omega

/-- The Young diagram with rows `κ_i + m(κ)`. -/
def shape {d : ℕ} (κ : Staircase d) : YoungDiagram :=
  YoungDiagram.ofRowLens (List.ofFn (shiftedRows κ))
    (List.sortedGE_ofFn_iff.mpr (shiftedRows_antitone κ))

/-- The Weyl module `V^d_κ` as an inner-product space: coordinates of the Schur module of
`shape κ` in its published orthonormal basis `schurBasis` (an isometric copy; every statement
below is invariant under the choice of orthonormal basis). -/
abbrev WeylModule {d : ℕ} (κ : Staircase d) := EuclideanSpace ℂ (SchurIndex (shape κ) d)

/-- `dim V^d_κ`. -/
def weylDim {d : ℕ} (κ : Staircase d) : ℕ := Module.finrank ℂ (WeylModule κ)

/-- The action `φ_κ(A) = det(A)^{-m(κ)} · A^{⊗cells}|_{V^d_κ}` of `A ∈ GL_d(ℂ)` (holomorphic
extension of the unitary representation; only invertible `A` and unitaries are used),
transported to `WeylModule κ` by the orthonormal basis. -/
def weylAction {d : ℕ} (κ : Staircase d) (A : Matrix (Fin d) (Fin d) ℂ) :
    WeylModule κ →ₗ[ℂ] WeylModule κ :=
  (A.det⁻¹) ^ twist κ •
    ((schurBasis (shape κ) d).repr.toLinearEquiv.toLinearMap ∘ₗ
      polynomialRepresentation (shape κ) A ∘ₗ
      (schurBasis (shape κ) d).repr.symm.toLinearEquiv.toLinearMap)

/-- A partition `λ` (Young diagram) with at most `d` rows read as a length-`d` staircase
(trailing zeros appended, Definition S5: partitions differing by trailing zeros are identified). -/
def ofDiagram (d : ℕ) (L : YoungDiagram) : Staircase d :=
  ⟨fun i => (L.rowLen i.val : ℤ), fun i j h => by
    have := L.rowLen_anti i.val j.val h
    show (L.rowLen j.val : ℤ) ≤ L.rowLen i.val
    exact_mod_cast this⟩

/-- Table S1 / Eq. (S127): `E^{i,j}_κ = d/dt φ_κ(I + t |i⟩⟨j|)|_{t=0}`, the infinitesimal
action of the matrix unit `|i⟩⟨j| ∈ gl_d(ℂ)` on `V^d_κ` (0-based indices). -/
def glAction {d : ℕ} (κ : Staircase d) (i j : Fin d) : WeylModule κ →ₗ[ℂ] WeylModule κ :=
  (deriv (fun t : ℂ => LinearMap.toContinuousLinearMap
    (weylAction κ (1 + t • Matrix.single i j (1 : ℂ)))) 0).toLinearMap

/-- Definition S4 with isometry: `U : V^d_μ → V^d_λ ⊗ V^d_ν` is an isometric `U(d)`-intertwiner,
`U†U = I` and `U φ_μ(g) = (φ_λ(g) ⊗ φ_ν(g)) U` for all `g ∈ U(d)`. -/
def IsIsometricIntertwiner {d : ℕ} (mu la nu : Staircase d)
    (U : WeylModule mu →ₗ[ℂ] WeylModule la ⊗[ℂ] WeylModule nu) : Prop :=
  LinearMap.adjoint (𝕜 := ℂ) (E := WeylModule mu)
      (F := WeylModule la ⊗[ℂ] WeylModule nu) U ∘ₗ U = LinearMap.id ∧
    ∀ g : Matrix.unitaryGroup (Fin d) ℂ,
      U ∘ₗ weylAction mu (g : Matrix (Fin d) (Fin d) ℂ) =
        TensorProduct.map (weylAction la (g : Matrix (Fin d) (Fin d) ℂ))
          (weylAction nu (g : Matrix (Fin d) (Fin d) ℂ)) ∘ₗ U

/-- `Hom_{U(d)}(V^d_μ, V^d_λ ⊗ V^d_ν)` (Definition S4). -/
def intertwiners {d : ℕ} (mu la nu : Staircase d) :
    Submodule ℂ (WeylModule mu →ₗ[ℂ] WeylModule la ⊗[ℂ] WeylModule nu) where
  carrier := {T | ∀ g : Matrix.unitaryGroup (Fin d) ℂ,
      T ∘ₗ weylAction mu (g : Matrix (Fin d) (Fin d) ℂ) =
        TensorProduct.map (weylAction la (g : Matrix (Fin d) (Fin d) ℂ))
          (weylAction nu (g : Matrix (Fin d) (Fin d) ℂ)) ∘ₗ T}
  add_mem' := by
    intro S T hS hT g
    rw [LinearMap.add_comp, LinearMap.comp_add, hS g, hT g]
  zero_mem' := by
    intro g
    simp
  smul_mem' := by
    intro c T hT g
    rw [LinearMap.smul_comp, LinearMap.comp_smul, hT g]

/-- Eq. (S8): the multiplicity `c^μ_{λ,ν}` of `V^d_μ` in `V^d_λ ⊗ V^d_ν`,
as `dim Hom_{U(d)}(V^d_μ, V^d_λ ⊗ V^d_ν)` (equal by Schur's lemma). -/
def cgMult {d : ℕ} (la nu mu : Staircase d) : ℕ := Module.finrank ℂ (intertwiners mu la nu)

/-- The diagonal unitary `I_{d−1} ⊕ z` (the `U(1)` factor on the last coordinate). -/
def lastPhase (d : ℕ) (z : ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun i => if i.val + 1 = d then z else 1

/-- Eq. (S111): the weight-`q` subspace `{v | φ_κ(I_{d−1} ⊕ z) v = z^q v ∀ |z| = 1}`. -/
def weightSpace {d : ℕ} (κ : Staircase d) (q : ℤ) : Submodule ℂ (WeylModule κ) :=
  ⨅ (z : ℂ) (_ : ‖z‖ = 1),
    LinearMap.ker (weylAction κ (lastPhase d z) - (z ^ q) • LinearMap.id)

/-- Table S1: `Q_{κ,q}`, the orthogonal projector onto the weight-`q` subspace of `V^d_κ`. -/
def weightProj {d : ℕ} (κ : Staircase d) (q : ℤ) : WeylModule κ →ₗ[ℂ] WeylModule κ :=
  (Submodule.starProjection (𝕜 := ℂ) (E := WeylModule κ) (weightSpace κ q)).toLinearMap

/-- The `V^l`-subspace of `V^d_κ` in the GT convention (S91): vectors fixed by every
`g = I_l ⊕ W ∈ U(d)` (unitaries fixing the first `l` basis vectors). For a partition `κ` with at
most `l` rows this is the copy of `V^l_κ` spanned by the GT patterns whose rows `l+1, …, d`
equal `κ` padded with zeros. -/
def branchSpace {d : ℕ} (κ : Staircase d) (l : ℕ) : Submodule ℂ (WeylModule κ) :=
  ⨅ (g : Matrix.unitaryGroup (Fin d) ℂ)
    (_ : ∀ i j : Fin d, i.val < l →
      (g : Matrix (Fin d) (Fin d) ℂ) j i = if j = i then 1 else 0),
    LinearMap.ker (weylAction κ (g : Matrix (Fin d) (Fin d) ℂ) - LinearMap.id)

/-- Table S1 / Eq. (S35): `P^{d,l}_κ`, the orthogonal projector onto the `V^l_κ`-subspace. -/
def branchProj {d : ℕ} (κ : Staircase d) (l : ℕ) : WeylModule κ →ₗ[ℂ] WeylModule κ :=
  (Submodule.starProjection (𝕜 := ℂ) (E := WeylModule κ) (branchSpace κ l)).toLinearMap

/-- Eq. (S115): the squared Hilbert–Schmidt norm `‖A‖²_HS = Tr(A†A)` (real part; it is real). -/
def hsNormSq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (A : E →ₗ[ℂ] F) : ℝ :=
  (LinearMap.trace ℂ E (LinearMap.adjoint (𝕜 := ℂ) (E := E) (F := F) A ∘ₗ A)).re

/-- Eqs. (S114), (S116): `B_q = (Q_{λ,0} ⊗ Q_{ν,q}) U Q_{μ,q}`. -/
def cgBlock {d : ℕ} (mu la nu : Staircase d)
    (U : WeylModule mu →ₗ[ℂ] WeylModule la ⊗[ℂ] WeylModule nu) (q : ℤ) :
    WeylModule mu →ₗ[ℂ] WeylModule la ⊗[ℂ] WeylModule nu :=
  TensorProduct.map (weightProj la 0) (weightProj nu q) ∘ₗ U ∘ₗ weightProj mu q

end CloningCopy


