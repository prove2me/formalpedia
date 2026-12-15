-- Prove2me | Definitions.hex_47.hex_12.Def_GeneralizedRamanujan_Defs
-- name    : GeneralizedRamanujan_Defs
-- status  : Definition
-- author  : @LG
-- created : 2026-12-15T17:45:12.912209+00:00
-- url     : https://prove2.me/theorems/47123e42-22c3-5205-a056-c0133c43f425
-- title:
--   Generalized Ramanujan definitions (source verbatim)
-- statement:
--   Transplanted verbatim from the source: adeles and GL_n(A_K), cusp forms (IsUnitaryCuspForm), Hecke operators and spherical eigenforms (IsSphericalHeckeEigenformAt), the Satake polynomial (satakePolynomialEval), place matrices and maximal compacts, slabs, and temperedness via local matrix coefficients (IsTemperedAt). A carefully-developed non-vacuous formalization (the author addresses vacuity and junk values). Uses Mathlib number-field/adele and measure machinery.
-- source:
--   https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wpc-generalized-ramanujan.lean

import Mathlib

namespace GeneralizedRamanujan

open NumberField IsDedekindDomain MeasureTheory
open scoped Topology

noncomputable section

/-- The adele ring `𝔸_K = K_∞ × 𝔸_{K,f}` of the number field `K`. -/
abbrev Adeles (K : Type) [Field K] [NumberField K] : Type := AdeleRing (𝓞 K) K

/-- The adelic group `GL_n(𝔸_K)`. -/
abbrev GLA (K : Type) [Field K] [NumberField K] (n : ℕ) : Type :=
  Matrix.GeneralLinearGroup (Fin n) (Adeles K)

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

/-- The component `g_v ∈ GL_n(K_v)` of `g ∈ GL_n(𝔸_K)` at the finite place `v`. -/
def localMatrix (v : HeightOneSpectrum (𝓞 K)) (g : GLA K n) :
    Matrix (Fin n) (Fin n) (v.adicCompletion K) :=
  (g : Matrix (Fin n) (Fin n) (Adeles K)).map fun a => a.2 v

/-- `h` is concentrated at the finite place `v`: its archimedean component and its components
at all finite places `w ≠ v` are the identity matrix. -/
def IsSupportedAt (v : HeightOneSpectrum (𝓞 K)) (h : GLA K n) : Prop :=
  (∀ i j, ((h : Matrix (Fin n) (Fin n) (Adeles K)) i j).1 =
    (1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing K)) i j) ∧
  ∀ w, w ≠ v → localMatrix w h = 1

/-- `h` is an element of `GL_n(𝒪_v)`, placed at `v`: `h_v` and `h_v⁻¹` have entries in `𝒪_v`. -/
def IsInMaximalCompactAt (v : HeightOneSpectrum (𝓞 K)) (h : GLA K n) : Prop :=
  IsSupportedAt v h ∧ (∀ i j, localMatrix v h i j ∈ v.adicCompletionIntegers K) ∧
    ∀ i j, localMatrix v h⁻¹ i j ∈ v.adicCompletionIntegers K

/-- `h` is an element of `GL_n(𝒪_v) diag(ϖ_v,…,ϖ_v,1,…,1) GL_n(𝒪_v)` (`k` entries `ϖ_v`),
placed at `v`: `h_v` and `ϖ_v h_v⁻¹` have entries in `𝒪_v`, and `v(det h_v) = k`. -/
def IsInHeckeDoubleCosetAt (v : HeightOneSpectrum (𝓞 K)) (k : ℕ) (h : GLA K n) : Prop :=
  IsSupportedAt v h ∧ (∀ i j, Valued.v (localMatrix v h i j) ≤ 1) ∧
    (∀ i j, Valued.v (localMatrix v h⁻¹ i j) ≤ WithZero.exp (1 : ℤ)) ∧
    Valued.v (localMatrix v h).det = WithZero.exp (-(k : ℤ))

/-- `R` is a set of representatives of the cosets `r GL_n(𝒪_v)` contained in the Hecke double
coset `GL_n(𝒪_v) t_k GL_n(𝒪_v)` at `v`. -/
def IsHeckeCosetReps (v : HeightOneSpectrum (𝓞 K)) (k : ℕ) (R : Finset (GLA K n)) : Prop :=
  (∀ r ∈ R, IsInHeckeDoubleCosetAt v k r) ∧
    ∀ h, IsInHeckeDoubleCosetAt v k h → ∃! r, r ∈ R ∧ IsInMaximalCompactAt v (r⁻¹ * h)

/-- `φ` is spherical at `v` (right `GL_n(𝒪_v)`-invariant) and an eigenfunction of the Hecke
operators `T_{v,k}`, `0 ≤ k ≤ n`, with eigenvalues `c k`:
`(T_{v,k} φ)(g) = ∑_{r ∈ R} φ (g r) = c k * φ g`. -/
def IsSphericalHeckeEigenformAt (φ : GLA K n → ℂ) (v : HeightOneSpectrum (𝓞 K)) (c : ℕ → ℂ) :
    Prop :=
  (∀ g u, IsInMaximalCompactAt v u → φ (g * u) = φ g) ∧
    ∀ k, k ≤ n → ∀ R : Finset (GLA K n), IsHeckeCosetReps v k R →
      ∀ g, ∑ r ∈ R, φ (g * r) = c k * φ g

/-- The block `[[0, X], [0, 0]]` (`X` of size `r × (n - r)`) with archimedean entries `x` and
finite components `0`. -/
def unipotentPart (r : ℕ) (x : Fin r → Fin (n - r) → InfiniteAdeleRing K) :
    Matrix (Fin n) (Fin n) (Adeles K) := fun i j =>
  if h : (i : ℕ) < r ∧ r ≤ (j : ℕ) then
    ((x ⟨i, h.1⟩ ⟨j - r, by have := j.isLt; omega⟩, 0) :
      InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K)
  else 0

/-- `n_∞(x) = [[1_r, x], [0, 1_{n-r}]] ∈ N(K_∞) ⊆ GL_n(𝔸_K)`, the unipotent radical of the
standard maximal parabolic of type `(r, n - r)`, at the infinite places (identity at the
finite places). Its inverse is `n_∞(-x)`. -/
def unipotent (r : ℕ) (x : Fin r → Fin (n - r) → InfiniteAdeleRing K) : GLA K n :=
  have hX : unipotentPart r x * unipotentPart r x = 0 := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h1 : (i : ℕ) < r ∧ r ≤ (j : ℕ)
    · have h2 : ¬((j : ℕ) < r ∧ r ≤ (k : ℕ)) := fun h => absurd h1.2 (Nat.not_le.mpr h.1)
      simp [unipotentPart, h2]
    · simp [unipotentPart, h1]
  ⟨1 + unipotentPart r x, 1 - unipotentPart r x,
    by simp only [mul_sub, add_mul, one_mul, mul_one, hX]; abel,
    by simp only [sub_mul, mul_add, one_mul, mul_one, hX]; abel⟩

/-- The lattice `M_{r×m}(N 𝒪_K)` in `M_{r×m}(K_∞)`. -/
def unipotentLattice (r m N : ℕ) : AddSubgroup (Fin r → Fin m → InfiniteAdeleRing K) where
  carrier := {x | ∀ i j, ∃ a : 𝓞 K, x i j = algebraMap K (InfiniteAdeleRing K) ((N : K) * (a : K))}
  add_mem' := by
    intro x y hx hy i j
    obtain ⟨a, ha⟩ := hx i j
    obtain ⟨b, hb⟩ := hy i j
    exact ⟨a + b, by simp [ha, hb, mul_add]⟩
  zero_mem' := fun i j => ⟨0, by simp⟩
  neg_mem' := by
    intro x hx i j
    obtain ⟨a, ha⟩ := hx i j
    exact ⟨-a, by simp [ha]⟩

/-- Cuspidality: the constant term of `φ` along the unipotent radical of every standard maximal
parabolic vanishes, computed (see the module docstring) as the integral over a fundamental
domain of a lattice of periods `M_{r×(n-r)}(N 𝒪_K)` of `x ↦ φ (n_∞(x) g)` on `M_{r×(n-r)}(K_∞)`,
against any Haar measure. -/
def IsCuspidal (φ : GLA K n → ℂ) : Prop :=
  ∀ r : ℕ, 0 < r → r < n → ∀ (g : GLA K n) (N : ℕ), 0 < N →
    (∀ x, ∀ y ∈ unipotentLattice (K := K) r (n - r) N,
      φ (unipotent r (x + y) * g) = φ (unipotent r x * g)) →
    letI : MeasurableSpace (Fin r → Fin (n - r) → InfiniteAdeleRing K) := borel _
    ∀ μ : Measure (Fin r → Fin (n - r) → InfiniteAdeleRing K), μ.IsAddHaarMeasure →
    ∀ D, IsAddFundamentalDomain (unipotentLattice (K := K) r (n - r) N) D μ →
      ∫ x in D, φ (unipotent r x * g) ∂μ = 0

/-- Smoothness at the finite places: `φ` is right invariant under every element with trivial
archimedean component of some neighbourhood of `1`, i.e. under an open subgroup of
`GL_n(𝔸_f)`. -/
def IsSmooth (φ : GLA K n → ℂ) : Prop :=
  ∃ W ∈ 𝓝 (1 : GLA K n), ∀ h ∈ W,
    (∀ i j, ((h : Matrix (Fin n) (Fin n) (Adeles K)) i j).1 =
      (1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing K)) i j) →
    ∀ g, φ (g * h) = φ g

/-- `φ` is a nonzero bounded continuous smooth cusp form on `GL_n(K)\GL_n(𝔸_K)` with unitary
central character `ω`. -/
def IsUnitaryCuspForm (φ : GLA K n → ℂ) (ω : (Adeles K)ˣ → ℂ) : Prop :=
  (∃ g, φ g ≠ 0) ∧ Continuous φ ∧ (∃ C : ℝ, ∀ g, ‖φ g‖ ≤ C) ∧
  (∀ (γ : Matrix.GeneralLinearGroup (Fin n) K) g,
    φ (Matrix.GeneralLinearGroup.map (algebraMap K (Adeles K)) γ * g) = φ g) ∧
  (∀ z, ‖ω z‖ = 1) ∧
  (∀ z g, φ (Units.map (Matrix.scalar (Fin n) : Adeles K →+* _).toMonoidHom z * g) = ω z * φ g) ∧
  IsSmooth φ ∧ IsCuspidal φ

/-- The Satake (Hecke) polynomial of a spherical eigenform at a finite place with residue field
of size `q` and Hecke eigenvalues `c k`, evaluated at `X`:
`∑_{k=0}^n (-1)^k q^{-k(n-k)/2} c k X^{n-k}`. If `c k = q^{k(n-k)/2} e_k(α_1, …, α_n)` this is
`∏_j (X - α_j)`, so its roots are the Satake parameters. -/
def satakePolynomialEval (n q : ℕ) (c : ℕ → ℂ) (X : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    (-1 : ℂ) ^ k * c k / (Real.sqrt q : ℂ) ^ (k * (n - k)) * X ^ (n - k)

open Classical in
/-- The element of `GL_n(𝔸_K)` given by an invertible matrix `A ∈ M_n(𝔸_K)`, and `1` if `A` is
not invertible. `IsTemperedAt` applies it only to invertible matrices (`k ∈ Kmax`, `det M ≠ 0`). -/
def toGL (A : Matrix (Fin n) (Fin n) (Adeles K)) : GLA K n :=
  if h : IsUnit A then h.unit else 1

open Classical in
/-- The adele with component `a` at the infinite place `v` and `0` at every other place. -/
def infiniteSingle (v : InfinitePlace K) (a : v.Completion) : Adeles K :=
  ((Pi.single v a : InfiniteAdeleRing K), 0)

open Classical in
/-- The adele with component `a` at the finite place `v` and `0` at every other place. -/
def finiteSingle (v : HeightOneSpectrum (𝓞 K)) (a : v.adicCompletion K) : Adeles K :=
  (0, RestrictedProduct.single (fun w : HeightOneSpectrum (𝓞 K) => w.adicCompletionIntegers K)
    v a)

/-- The matrix in `M_n(𝔸_K)` with component `M` at the infinite place `v` and the identity matrix
at every other place. -/
def infinitePlaceMatrix (v : InfinitePlace K) (M : Matrix (Fin n) (Fin n) v.Completion) :
    Matrix (Fin n) (Fin n) (Adeles K) :=
  1 + (M - 1).map (infiniteSingle v)

/-- The matrix in `M_n(𝔸_K)` with component `M` at the finite place `v` and the identity matrix
at every other place. -/
def finitePlaceMatrix (v : HeightOneSpectrum (𝓞 K))
    (M : Matrix (Fin n) (Fin n) (v.adicCompletion K)) : Matrix (Fin n) (Fin n) (Adeles K) :=
  1 + (M - 1).map (finiteSingle v)

/-- The standard maximal compact subgroup of `GL_n(K_v)` at an infinite place: the matrices
preserving the standard Euclidean (real place, `O(n)`) or Hermitian (complex place, `U(n)`)
norm on `K_v^n`. -/
def infiniteMaxCompact (v : InfinitePlace K) : Set (Matrix (Fin n) (Fin n) v.Completion) :=
  {k | ∀ x : Fin n → v.Completion, ∑ i, ‖k.mulVec x i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2}

/-- At an infinite place: the matrices with `1 ≤ ‖det M‖ ≤ 2`. This contains a fundamental domain
of `GL_n(K_v)` modulo the positive scalars, and the Haar measure of `GL_n(K_v)` is bounded above
and below by constant multiples of an additive Haar measure of `M_n(K_v)` on it. -/
def infiniteSlab (v : InfinitePlace K) : Set (Matrix (Fin n) (Fin n) v.Completion) :=
  {M | 1 ≤ ‖M.det‖ ∧ ‖M.det‖ ≤ 2}

/-- The maximal compact subgroup `GL_n(𝒪_v)` of `GL_n(K_v)` at a finite place. -/
def finiteMaxCompact (v : HeightOneSpectrum (𝓞 K)) :
    Set (Matrix (Fin n) (Fin n) (v.adicCompletion K)) :=
  {k | (∀ i j, Valued.v (k i j) ≤ 1) ∧ Valued.v k.det = 1}

/-- At a finite place: the open subgroup `{g : |det g|_v = 1}` of `GL_n(K_v)`, on which the Haar
measure of `GL_n(K_v)` is the restriction of an additive Haar measure of `M_n(K_v)`. -/
def finiteSlab (v : HeightOneSpectrum (𝓞 K)) :
    Set (Matrix (Fin n) (Fin n) (v.adicCompletion K)) :=
  {M | Valued.v M.det = 1}

/-- Temperedness at one place `v` of the local components `π_v` of the cuspidal representations
with central character `ω`, through local matrix coefficients (see the module docstring).
`E M` is the matrix with component `M ∈ M_n(K_v)` at `v` and `1` elsewhere, `Kmax` is the maximal
compact subgroup `K_v` of `GL_n(K_v)`, and `slab` is the set on which integrability is tested.
For every finite family `f` of linearly independent cusp forms with central character `ω` whose
span `W` is stable under right translation by `K_v` (matrices `ρ k`) and under the operators
`Q R(g)`, `g ∈ GL_n(K_v)` (matrices `Φ g`), where `(Q h)(x) = ∫_{K_v} conj (tr ρ k) h(x k) dk`
(Haar probability `dk`), the function `g ↦ tr Φ g` is in `L^{2+ε}` for every `ε > 0`. -/
def IsTemperedAt {F : Type} [Field F] [TopologicalSpace F]
    (E : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) (Adeles K))
    (Kmax slab : Set (Matrix (Fin n) (Fin n) F)) (ω : (Adeles K)ˣ → ℂ) : Prop :=
  letI : MeasurableSpace (Matrix (Fin n) (Fin n) F) := borel _
  ∀ (d : ℕ) (f : Fin d → GLA K n → ℂ), (∀ i, IsUnitaryCuspForm (f i) ω) →
    LinearIndependent ℂ f →
  ∀ ρ : Matrix (Fin n) (Fin n) F → Matrix (Fin d) (Fin d) ℂ,
    (∀ k ∈ Kmax, ∀ j x, f j (x * toGL (E k)) = ∑ i, ρ k i j * f i x) →
  ∀ Φ : Matrix (Fin n) (Fin n) F → Matrix (Fin d) (Fin d) ℂ,
    (∀ ν : Measure (Matrix (Fin n) (Fin n) F), IsProbabilityMeasure ν → ν Kmaxᶜ = 0 →
      (∀ k ∈ Kmax, ν.map (k * ·) = ν) →
      ∀ M, M.det ≠ 0 → ∀ j x,
        ∫ k, starRingEnd ℂ (ρ k).trace * f j (x * toGL (E k) * toGL (E M)) ∂ν =
          ∑ i, Φ M i j * f i x) →
  ∀ μ : Measure (Matrix (Fin n) (Fin n) F), μ.IsAddHaarMeasure → ∀ ε : ℝ, 0 < ε →
    IntegrableOn (fun M => ‖(Φ M).trace‖ ^ (2 + ε)) slab μ

end

end GeneralizedRamanujan


