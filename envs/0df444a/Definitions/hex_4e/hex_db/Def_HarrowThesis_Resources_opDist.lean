-- Prove2me | Definitions.hex_4e.hex_db.Def_HarrowThesis_Resources_opDist
-- name    : HarrowThesis_Resources_opDist
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:11:24.327487+00:00
-- url     : https://prove2.me/theorems/4edbfa70-1f88-599e-8c5e-979f7fe8eef2
-- title:
--   States, quantum operations, trace norm, extensions and the relative distance $\|\mathcal M-\mathcal N\|_\omega$ of Eq. (1.3)
-- statement:
--   All systems are finite (p. 21). A system is a finite set $X$ (the index set of an orthonormal basis); a **state** (density operator) on $X$ is a positive semidefinite matrix of trace one; a joint system $AB$ is the product $A\times B$; a **quantum operation** $X\to Y$ is a completely positive, trace-preserving linear map from $X\times X$ to $Y\times Y$ matrices (Schrödinger picture, p. 22), via the published `MatrixMap.IsCompletelyPositive` and `MatrixMap.IsTracePreserving`. The **trace norm** is $\|A\|_1=\operatorname{Tr}\sqrt{A^\dagger A}$, the sum of the singular values (p. 25). A state $\zeta^{RA_1A_2}$ on a reference system $R$ and on $A_1A_2$ is an **extension** of $\omega^{A_1}$, written $\zeta\supseteq\omega$, if $\operatorname{Tr}_{RA_2}\zeta=\omega$ (p. 23).
--
--   For operations $\mathcal M,\mathcal N:A_1A_2\to B$ and a state $\omega^{A_1}$, the **relative distance** (Eq. (1.3), p. 26) is
--   $$\|\mathcal M-\mathcal N\|_{\omega}:=\max_{\zeta^{RA_1A_2}\supseteq\omega^{A_1}}\big\|(\mathrm{id}_R\otimes\mathcal M)\zeta-(\mathrm{id}_R\otimes\mathcal N)\zeta\big\|_1,$$
--   the maximum running over extensions on a reference system $R$ of every finite dimension $k$ ($R=\{1,\dots,k\}$). It is defined as a supremum in $[0,\infty]$ (for states and operations it is attained and at most $2$). The book uses it only for a state $\omega$; if $\omega$ is not a state, no extension exists and the empty supremum is $0$. Helpers: `onRel` regards a map on $X$ as a map on $X\times\{\ast\}$ (all of $X$ relative), `reindexIn` regroups the input systems, `chainComp M k` $=M_{k-1}\circ\dots\circ M_0$ for a chain $M_i:X_i\to X_{i+1}$.
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Eq. (1.3), p. 26, with §1.1.1–1.1.2, pp. 21–25

import Mathlib
import Definitions.hex_65.hex_3c.Def_QuantumInfo_Channels_Unbundled

/-!
# Relative distance of quantum operations (Harrow, Eq. (1.3))

Harrow, *Applications of coherent classical communication and the Schur transform to quantum
information theory*, arXiv:quant-ph/0512255v1, §1.1.2, pp. 24–26. All systems are finite
(p. 21): a system is a finite type `X`, its states are density matrices on `X`, a joint system
`AB` is the product type `A × B`, and a quantum operation `A → B` is a `MatrixMap A B ℂ`
(Schrödinger picture) that is completely positive and trace preserving.
-/

open scoped Matrix ComplexOrder MatrixMap

namespace HarrowThesis.Resources

/-- A **density operator** (state) on a finite system `X`: positive semidefinite, trace one
(Harrow, arXiv:quant-ph/0512255v1, p. 22). -/
def IsDensity {X : Type} [Fintype X] (ρ : Matrix X X ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A **quantum operation** (CPTP map) `X → Y` (Harrow, arXiv:quant-ph/0512255v1, p. 22), using
the published `MatrixMap.IsCompletelyPositive` / `MatrixMap.IsTracePreserving`. -/
def IsOperation {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (M : MatrixMap X Y ℂ) : Prop :=
  M.IsCompletelyPositive ∧ M.IsTracePreserving

/-- The **trace norm** `‖A‖₁ = Tr √(A†A)` (p. 25): the sum of the singular values of `A`, i.e. of
the square roots of the eigenvalues of the positive semidefinite matrix `A†A`. -/
noncomputable def traceNorm {X : Type} [Fintype X] [DecidableEq X] (A : Matrix X X ℂ) : ℝ :=
  ∑ i, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i)

/-- Partial trace over the second factor: `Tr_Y ρ^{XY}`. -/
def ptraceSnd {X Y : Type} [Fintype Y] (ρ : Matrix (X × Y) (X × Y) ℂ) : Matrix X X ℂ :=
  fun i j => ∑ y, ρ (i, y) (j, y)

/-- Partial trace over the first factor: `Tr_X ρ^{XY}`. -/
def ptraceFst {X Y : Type} [Fintype X] (ρ : Matrix (X × Y) (X × Y) ℂ) : Matrix Y Y ℂ :=
  fun i j => ∑ x, ρ (x, i) (x, j)

/-- `ζ^{R A₁ A₂} ⊇ ω^{A₁}`: `ζ`, a state on a reference system `R = Fin k` and on `A₁ A₂`, is an
**extension** of `ω` (p. 23): its restriction to `A₁` (trace over `R` and `A₂`) is `ω`. -/
def IsExtension {k : ℕ} {X1 X2 : Type} [Fintype X1] [Fintype X2]
    (ζ : Matrix (Fin k × (X1 × X2)) (Fin k × (X1 × X2)) ℂ) (ω : Matrix X1 X1 ℂ) : Prop :=
  IsDensity ζ ∧ ptraceSnd (ptraceFst ζ) = ω

/-- **Relative distance of two quantum operations**, Harrow, arXiv:quant-ph/0512255v1, Eq. (1.3),
p. 26: for `M, N : A₁A₂ → B` and a state `ω^{A₁}`,
`‖M − N‖_ω := max_{ζ^{RA₁A₂} ⊇ ω^{A₁}} ‖(id_R ⊗ M)ζ − (id_R ⊗ N)ζ‖₁`,
the maximum running over extensions of `ω` on a reference system `R` of every finite dimension
`k` (`R = Fin k`). The value is taken in `ℝ≥0∞` as a supremum (it is attained, the book's `max`;
for a state `ω` it is at most `2`). `A₁` is the relative and `A₂` the absolute input. -/
noncomputable def opDist {X1 X2 Y : Type} [Fintype X1] [Fintype X2] [Fintype Y]
    [DecidableEq X1] [DecidableEq X2] [DecidableEq Y]
    (M N : MatrixMap (X1 × X2) Y ℂ) (ω : Matrix X1 X1 ℂ) : ENNReal :=
  ⨆ (k : ℕ) (ζ : Matrix (Fin k × (X1 × X2)) (Fin k × (X1 × X2)) ℂ) (_ : IsExtension ζ ω),
    ENNReal.ofReal (traceNorm ((MatrixMap.id (Fin k) ℂ ⊗ₖₘ M) ζ - (MatrixMap.id (Fin k) ℂ ⊗ₖₘ N) ζ))

/-- A map with no absolute input, viewed on `X × Unit` (so that `opDist` applies with all of `X`
relative): `M ∘ (x ↦ (x, ⋆))`. -/
def onRel {X Y : Type} (M : MatrixMap X Y ℂ) : MatrixMap (X × Unit) Y ℂ :=
  M ∘ₗ MatrixMap.submatrix ℂ (fun x : X => (x, ()))

/-- Reindex the input of a map along an equivalence of systems: `M ∘ (reindex e)`, so that a map
on `X` becomes a map on `X'` for `e : X' ≃ X`. -/
def reindexIn {X X' Y : Type} (e : X' ≃ X) (M : MatrixMap X Y ℂ) : MatrixMap X' Y ℂ :=
  M ∘ₗ MatrixMap.submatrix ℂ e.symm

/-- Composition `M_k ∘ ⋯ ∘ M_1` of a chain of maps `M_i : X_{i-1} → X_i` (0-indexed: `M i : X i → X (i+1)`,
and `chainComp M k = M (k-1) ∘ ⋯ ∘ M 0 : X 0 → X k`; `chainComp M 0` is the identity). -/
def chainComp {X : ℕ → Type} (M : (i : ℕ) → MatrixMap (X i) (X (i + 1)) ℂ) :
    (k : ℕ) → MatrixMap (X 0) (X k) ℂ
  | 0 => LinearMap.id
  | k + 1 => M k ∘ₗ chainComp M k

end HarrowThesis.Resources


