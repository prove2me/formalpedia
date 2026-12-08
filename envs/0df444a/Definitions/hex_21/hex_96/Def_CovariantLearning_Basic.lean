-- Prove2me | Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
-- name    : CovariantLearning_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:51:01.30503+00:00
-- url     : https://prove2.me/theorems/21960a1b-9e8e-5b18-8c79-87354ba9a385
-- title:
--   States, norms, trace/diamond/Choi distances, channels, measurements as outcome laws, uniform sphere measure and the Hayashi law
-- statement:
--   # Basic quantum objects: states, norms, distances, channels, measurements
--
--   Yoshida, Okigami, Posta, Grinko, *Optimal learning of covariant quantum states and channels*,
--   arXiv:2609.39280v1, Sec. 2.1-2.2 (pp. 6-7, Eqs. (2)-(13)) and Sec. 2.4 (p. 9, Eq. (22)).
--
--   Conventions fixed for the whole mission.
--   * A finite-dimensional Hilbert space is `ι → ℂ` for a finite index type `ι`; operators are
--     `Matrix ι ι ℂ`. Tensor products are Kronecker products on product index types `ι × κ`
--     (first factor first); the `n`-fold tensor power of a space with basis `ι` has basis
--     `Fin n → ι`.
--   * `log` is the natural logarithm `Real.log` (paper, Sec. 2.1).
--   * Trace distance and diamond distance carry the factor `1/2` (Eqs. (2), (4)); the Choi trace
--     distance is the trace distance of normalized Choi states `J_Λ / d_I` (Eq. (6)).
--   * A measurement with outcomes in a measurable space `Ω` is encoded by its outcome law: an affine
--     map from density operators to probability measures on `Ω`. Such maps are exactly the POVMs
--     (`A ↦ Tr[ρ E(A)]`); the encoding avoids writing operator-valued measures.
-- source:
--   Yoshida, Okigami, Posta, Grinko, arXiv:2609.39280v1, Sec. 2.2 (pp. 6-7, Eqs. (2)-(13)), Sec. 2.4 (p. 9, Eq. (22))

import Mathlib

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

noncomputable section

/-!
# Basic quantum objects: states, norms, distances, channels, measurements

Yoshida, Okigami, Posta, Grinko, *Optimal learning of covariant quantum states and channels*,
arXiv:2609.39280v1, Sec. 2.1-2.2 (pp. 6-7, Eqs. (2)-(13)) and Sec. 2.4 (p. 9, Eq. (22)).

Conventions fixed for the whole mission.
* A finite-dimensional Hilbert space is `ι → ℂ` for a finite index type `ι`; operators are
  `Matrix ι ι ℂ`. Tensor products are Kronecker products on product index types `ι × κ`
  (first factor first); the `n`-fold tensor power of a space with basis `ι` has basis
  `Fin n → ι`.
* `log` is the natural logarithm `Real.log` (paper, Sec. 2.1).
* Trace distance and diamond distance carry the factor `1/2` (Eqs. (2), (4)); the Choi trace
  distance is the trace distance of normalized Choi states `J_Λ / d_I` (Eq. (6)).
* A measurement with outcomes in a measurable space `Ω` is encoded by its outcome law: an affine
  map from density operators to probability measures on `Ω`. Such maps are exactly the POVMs
  (`A ↦ Tr[ρ E(A)]`); the encoding avoids writing operator-valued measures.
-/

namespace CovariantLearning

open MeasureTheory

/-- Borel σ-algebra on complex matrices (used for outcome spaces whose points are matrices). -/
instance matrixMeasurableSpace (ι κ : Type*) : MeasurableSpace (Matrix ι κ ℂ) := borel _

instance matrixBorelSpace (ι κ : Type*) : BorelSpace (Matrix ι κ ℂ) := ⟨rfl⟩

section States

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A density operator: positive semidefinite with unit trace. -/
def IsDensity (ρ : Matrix ι ι ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- Square root of a (positive semidefinite) operator, by the continuous functional calculus. -/
def msqrt (A : Matrix ι ι ℂ) : Matrix ι ι ℂ := cfc Real.sqrt A

/-- Singular values of a rectangular matrix `X`: square roots of the eigenvalues of `X†X`. -/
def singVals {m : Type*} [Fintype m] (X : Matrix m ι ℂ) : ι → ℝ :=
  fun i => Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues i)

/-- Trace norm `‖X‖₁ = Tr √(X†X)` (Eq. (3)). -/
def traceNorm {m : Type*} [Fintype m] (X : Matrix m ι ℂ) : ℝ := ∑ i, singVals X i

/-- Operator norm `‖X‖_∞` (Eq. (12)): the largest singular value (`0` on an empty index type). -/
def opNorm {m : Type*} [Fintype m] (X : Matrix m ι ℂ) : ℝ := ⨆ i, singVals X i

/-- Hilbert-Schmidt (Schatten-2) norm `‖X‖₂ = (Tr X†X)^{1/2}` (Eq. (11), `q = 2`). -/
def hsNorm {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℂ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, Complex.normSq (X i j))

/-- Euclidean norm `‖v‖₂` of a vector. -/
def vnorm {m : Type*} [Fintype m] (v : m → ℂ) : ℝ := Real.sqrt (∑ i, Complex.normSq (v i))

/-- Trace distance `d_tr(ρ, σ) = ½‖ρ - σ‖₁` (Eq. (2)). -/
def trDist (ρ σ : Matrix ι ι ℂ) : ℝ := traceNorm (ρ - σ) / 2

/-- Squared fidelity `F(ρ, σ) = ‖√ρ √σ‖₁²` (Eq. (111)). -/
def fid (ρ σ : Matrix ι ι ℂ) : ℝ := (traceNorm (msqrt ρ * msqrt σ)) ^ 2

/-- Total variation distance of two distributions on a finite set (Eq. (13)). -/
def tvDist {X : Type*} [Fintype X] (p q : X → ℝ) : ℝ := (∑ x, |p x - q x|) / 2

/-- Outer product `|v⟩⟨w|`. -/
def outer {m n : Type*} (v : m → ℂ) (w : n → ℂ) : Matrix m n ℂ :=
  Matrix.of fun a b => v a * star (w b)

/-- The column vector of a vector, as a one-column matrix (`|v⟩ : ℂ → H`). -/
def col {m : Type*} (v : m → ℂ) : Matrix m Unit ℂ := Matrix.of fun a _ => v a

/-- `⟨v|A|v⟩`. -/
def expect (A : Matrix ι ι ℂ) (v : ι → ℂ) : ℂ := star v ⬝ᵥ (A *ᵥ v)

/-- `n`-fold tensor power `A^{⊗n}` of an operator, on the basis `Fin n → ι`. -/
def tpow (n : ℕ) {m : Type*} (A : Matrix m ι ℂ) : Matrix (Fin n → m) (Fin n → ι) ℂ :=
  Matrix.of fun y x => ∏ i, A (y i) (x i)

/-- `n`-fold tensor power `v^{⊗n}` of a vector. -/
def tpowVec (n : ℕ) (v : ι → ℂ) : (Fin n → ι) → ℂ := fun x => ∏ i, v (x i)

/-- The tensor factor permutation `π(σ)|i₁ ⋯ iₙ⟩ = |i_{σ⁻¹(1)} ⋯ i_{σ⁻¹(n)}⟩` (Eq. (14)) on
`n` copies of an arbitrary finite system `ι`. -/
def permOp (n : ℕ) (ι : Type*) [DecidableEq ι] (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  Matrix.of fun y x => if y = x ∘ σ.symm then 1 else 0

/-- Entrywise complex conjugate `X̄` of a matrix. -/
def mconj {m n : Type*} (X : Matrix m n ℂ) : Matrix m n ℂ := X.map star

/-- Partial trace over the first tensor factor: `Tr_A : L(A ⊗ B) → L(B)`. -/
def ptrace1 (X : Matrix (ι × κ) (ι × κ) ℂ) : Matrix κ κ ℂ :=
  Matrix.of fun b b' => ∑ a, X (a, b) (a, b')

/-- Partial trace over the second tensor factor: `Tr_B : L(A ⊗ B) → L(A)`. -/
def ptrace2 (X : Matrix (ι × κ) (ι × κ) ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun a a' => ∑ b, X (a, b) (a', b)

/-- An isometry `W : ℂ^ι → ℂ^κ`, i.e. `W†W = 1`. -/
def IsIsometry (W : Matrix κ ι ℂ) : Prop := Wᴴ * W = 1

/-- A unitary between two index types of equal size: `U†U = 1` and `UU† = 1`. -/
def IsUnitaryMap (U : Matrix κ ι ℂ) : Prop := Uᴴ * U = 1 ∧ U * Uᴴ = 1

/-- The maximally mixed state `1/|ι|`. -/
def maxMixed (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℂ :=
  ((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ)

end States

section Channels

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Linear maps `L(ℂ^ι) → L(ℂ^κ)` (superoperators). -/
abbrev LMap (ι κ : Type*) [Fintype ι] [Fintype κ] := Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ

/-- The Choi operator `J_Λ = Σ_{i,j} |i⟩⟨j| ⊗ Λ(|i⟩⟨j|)` (Eq. (6)), input factor first. -/
def choi (Λ : LMap ι κ) : Matrix (ι × κ) (ι × κ) ℂ :=
  Matrix.of fun p q => Λ (Matrix.single p.1 q.1 1) p.2 q.2

/-- Normalized Choi state `ρ_Λ = J_Λ / d_I` (Eq. (6)). -/
def normChoi (Λ : LMap ι κ) : Matrix (ι × κ) (ι × κ) ℂ :=
  ((Fintype.card ι : ℂ)⁻¹) • choi Λ

/-- A quantum channel: completely positive (positive semidefinite Choi operator) and trace
preserving. -/
def IsCPTP (Λ : LMap ι κ) : Prop :=
  (choi Λ).PosSemidef ∧ ∀ X : Matrix ι ι ℂ, (Λ X).trace = X.trace

/-- The action of `1_{L(ℂ^r)} ⊗ Φ` on operators on `ℂ^r ⊗ ℂ^ι`, for any map `Φ` on operators
(applied block by block). -/
def idTensorFun (r : ℕ) (Φ : Matrix ι ι ℂ → Matrix κ κ ℂ) (X : Matrix (Fin r × ι) (Fin r × ι) ℂ) :
    Matrix (Fin r × κ) (Fin r × κ) ℂ :=
  Matrix.of fun p q => Φ (Matrix.of fun i j => X (p.1, i) (q.1, j)) p.2 q.2

/-- The action of `1_{L(ℂ^r)} ⊗ Λ` on operators on `ℂ^r ⊗ ℂ^ι`. -/
def idTensor (r : ℕ) (Λ : LMap ι κ) (X : Matrix (Fin r × ι) (Fin r × ι) ℂ) :
    Matrix (Fin r × κ) (Fin r × κ) ℂ := idTensorFun r Λ X

/-- The diamond norm of a map on operators (Eq. (5)):
`sup_{r ≥ 1} sup_{X ≠ 0} ‖(1 ⊗ Φ)(X)‖₁ / ‖X‖₁`. It is used for linear maps (for which the supremum
is finite); a map given by a formula (a circuit) is passed as a function. -/
def diamondNormFun (Φ : Matrix ι ι ℂ → Matrix κ κ ℂ) : ℝ :=
  sSup {x : ℝ | ∃ (r : ℕ) (X : Matrix (Fin r × ι) (Fin r × ι) ℂ), 1 ≤ r ∧ X ≠ 0 ∧
    x = traceNorm (idTensorFun r Φ X) / traceNorm X}

/-- The diamond norm (Eq. (5)) of a linear map. -/
def diamondNorm (Λ : LMap ι κ) : ℝ := diamondNormFun Λ

/-- Diamond distance `d_⋄(Λ, Γ) = ½‖Λ - Γ‖_⋄` (Eq. (4)). -/
def dDiamond (Λ Γ : LMap ι κ) : ℝ := diamondNorm (Λ - Γ) / 2

/-- Diamond distance `½‖Φ - Ψ‖_⋄` of two (linear) maps given as functions on operators. -/
def dDiamondFun (Φ Ψ : Matrix ι ι ℂ → Matrix κ κ ℂ) : ℝ := diamondNormFun (fun X => Φ X - Ψ X) / 2

/-- Choi trace distance `d_tr(ρ_Λ, ρ_Γ)` (Eq. (4)). -/
def choiDist (Λ Γ : LMap ι κ) : ℝ := trDist (normChoi Λ) (normChoi Γ)

/-- The conjugation map `X ↦ W X W†` (an isometry channel when `W` is an isometry). -/
def conjMap (W : Matrix κ ι ℂ) : LMap ι κ where
  toFun X := W * X * Wᴴ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp

/-- Diamond distance of isometries (Eq. (7)): the diamond distance of their isometry channels. -/
def dDiamondIso (W W' : Matrix κ ι ℂ) : ℝ := dDiamond (conjMap W) (conjMap W')

/-- Choi vector `|W⟩⟩ = Σ_i |i⟩ ⊗ W|i⟩` (Eq. (9)). -/
def choiVec (W : Matrix κ ι ℂ) : ι × κ → ℂ := fun p => W p.2 p.1

/-- Normalized Choi state of an isometry `ρ_W = |W⟩⟩⟨⟨W| / d_I` (Eq. (8)). -/
def isoChoiState (W : Matrix κ ι ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  ((Fintype.card ι : ℂ)⁻¹) • outer (choiVec W) (choiVec W)

/-- Choi trace distance of isometries (Eq. (10)). -/
def choiDistIso (W W' : Matrix κ ι ℂ) : ℝ := trDist (isoChoiState W) (isoChoiState W')

/-- `n`-fold parallel use `Λ^{⊗n}` of a superoperator. -/
def tensorPowMap (n : ℕ) (Λ : LMap ι κ) : LMap (Fin n → ι) (Fin n → κ) where
  toFun X := Matrix.of fun y y' =>
    ∑ x : Fin n → ι, ∑ x' : Fin n → ι, X x x' *
      ∏ i, Λ (Matrix.single (x i) (x' i) 1) (y i) (y' i)
  map_add' X Y := by
    ext y y'
    simp [Finset.sum_add_distrib, add_mul]
  map_smul' c X := by
    ext y y'
    simp [Finset.mul_sum, mul_assoc]

/-- The superoperator `Λ ⊗ id_R` on `L(ℂ^ι ⊗ ℂ^R)`. -/
def tensorIdRight {R : Type*} [Fintype R] [DecidableEq R] (Λ : LMap ι κ) :
    LMap (ι × R) (κ × R) where
  toFun X := Matrix.of fun p q =>
    Λ (X.submatrix (fun i => (i, p.2)) (fun j => (j, q.2))) p.1 q.1
  map_add' X Y := by
    ext p q
    simp [Matrix.submatrix_add]
  map_smul' c X := by
    ext p q
    simp [Matrix.submatrix_smul]

end Channels

section Measurements

/-- A measurement on `ℂ^ι` with outcomes in the measurable space `Ω`, encoded by its outcome law:
for every density operator `ρ` a probability measure `law ρ` on `Ω`, affine in `ρ`. Affine maps from
density operators to probability measures are exactly the POVMs `A ↦ Tr[ρ E(A)]`. -/
structure Meas (ι : Type*) [Fintype ι] (Ω : Type*) [MeasurableSpace Ω] where
  /-- The outcome distribution of the measurement on the state `ρ`. -/
  law : Matrix ι ι ℂ → Measure Ω
  isProb : ∀ ρ : Matrix ι ι ℂ, IsDensity ρ → IsProbabilityMeasure (law ρ)
  affine : ∀ ρ σ : Matrix ι ι ℂ, IsDensity ρ → IsDensity σ → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    law ((t : ℂ) • ρ + ((1 - t : ℝ) : ℂ) • σ) = ENNReal.ofReal t • law ρ + ENNReal.ofReal (1 - t) • law σ

end Measurements

section Sphere

/-- The standard complex Gaussian on `ℂ`: real and imaginary parts independent `N(0, 1/2)`. -/
def stdCGauss : Measure ℂ :=
  ((ProbabilityTheory.gaussianReal 0 (1 / 2 : NNReal)).prod
    (ProbabilityTheory.gaussianReal 0 (1 / 2 : NNReal))).map (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I)

/-- The normalized uniform (unitarily invariant) probability measure `du` on the unit sphere of
`ℂ^κ` (`ℂ^q` for `κ = Fin q`), realized as the law of `g / ‖g‖₂` for a standard complex Gaussian
vector `g` (the direction of a standard Gaussian vector is uniform on the sphere). It is a measure
on the vectors `κ → ℂ`, concentrated on the unit sphere of the Euclidean norm `vnorm` when `κ` is
nonempty. -/
def sphereUnif (κ : Type*) [Fintype κ] : Measure (κ → ℂ) :=
  (Measure.pi fun _ : κ => stdCGauss).map (fun g => ((vnorm g : ℂ)⁻¹) • g)

/-- `D_{t,q} = dim Sym^t(ℂ^q) = binom(t + q - 1, t)` (Eq. (22)). -/
def symDim (t q : ℕ) : ℕ := Nat.choose (t + q - 1) t

/-- The Hayashi measurement outcome law (Eq. (22)): for an operator `ρ` on `(ℂ^q)^{⊗t}`
(`q = |κ|`), the measure `A ↦ Tr[ρ H_{t,q}(A)] = D_{t,q} ∫_A ⟨u^{⊗t}|ρ|u^{⊗t}⟩ du` on unit vectors
`u ∈ ℂ^q`. It is a probability measure when `ρ` is a density operator supported on `Sym^t(ℂ^q)`.
Outcomes are unit vectors (not rays). -/
def hayashiLaw (t : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ] (ρ : Matrix (Fin t → κ) (Fin t → κ) ℂ) :
    Measure (κ → ℂ) :=
  (sphereUnif κ).withDensity fun u =>
    ENNReal.ofReal ((symDim t (Fintype.card κ) : ℝ) * (expect ρ (tpowVec t u)).re)

/-- Pure-state Hayashi law: the Hayashi measurement on `|ψ⟩^{⊗t}`. -/
def hayashiPure (t : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ] (ψ : κ → ℂ) : Measure (κ → ℂ) :=
  hayashiLaw t (outer (tpowVec t ψ) (tpowVec t ψ))

/-- The symmetric subspace `Sym^t(ℂ^q)`: vectors invariant under every tensor factor
permutation. -/
def symSubspace (t : ℕ) (κ : Type*) [Fintype κ] [DecidableEq κ] :
    Submodule ℂ ((Fin t → κ) → ℂ) where
  carrier := {v | ∀ σ : Equiv.Perm (Fin t), (permOp t κ σ) *ᵥ v = v}
  add_mem' {v w} hv hw σ := by simp [Matrix.mulVec_add, hv σ, hw σ]
  zero_mem' σ := by simp
  smul_mem' c v hv σ := by simp [Matrix.mulVec_smul, hv σ]

/-- An operator `ρ` is supported on the subspace `S`: `ρ = P ρ P` for the orthogonal projection,
i.e. its range lies in `S` and it vanishes on `S^⊥`; for positive operators this is
`ρ v ∈ S` for all `v` and `ρ v = 0` for `v ⊥ S`. -/
def SupportedOn {m : Type*} [Fintype m] (S : Submodule ℂ (m → ℂ)) (ρ : Matrix m m ℂ) : Prop :=
  (∀ v, ρ *ᵥ v ∈ S) ∧ ∀ v, (∀ w ∈ S, star w ⬝ᵥ v = 0) → ρ *ᵥ v = 0

end Sphere

end CovariantLearning


