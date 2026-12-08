-- Prove2me | Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
-- name    : SymBreakQGT_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:52:05.058095+00:00
-- url     : https://prove2.me/theorems/fc7d835b-7a52-5b4b-96ae-66b163f022dd
-- title:
--   States, projective representations, symmetry subgroup, covariant channels, achievable rates and the conversion rate R(ρ→ρ′)
-- statement:
--   # Resource theory of asymmetry: states, representations, covariant channels, conversion rate
--
--   K. Yamaguchi, H. Tajima, *Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric
--   Tensors*, arXiv:2609.11926v3, Section II A (pp. 2-3, Eqs. (1)-(3)) and SM p. 1 (PDF 11).
--
--   * `IsState ρ` — a density matrix (positive semidefinite, trace one) on `ℂ^d`, `d` a finite type.
--   * `A^{⊗n}` is the published `ShadowTomography.UpperBound.tensorPow A n` on `(ℂ^d)^{⊗n}`, indexed by
--     `Fin n → d` (entries `Π_k A_{x_k y_k}`).
--   * `traceNorm A` — `‖A‖₁ = Tr √(A†A)`; `opNorm A` — the operator norm `sup_{‖v‖=1} ‖Av‖`;
--     `opNormRect A` — the same for a rectangular matrix.
--   * `IsProjUnitaryRep U` — `U(g)` unitary and `U(g₂)U(g₁) = ω(g₂,g₁) U(g₂g₁)` with `|ω| = 1`;
--     `IsUnitaryRep U` — the nonprojective case `ω ≡ 1`.
--   * `conjAct U g ρ = U(g) ρ U(g)†` (the paper's `𝒰_g(ρ)`), `Sym U ρ = {g | 𝒰_g(ρ) = ρ}` (Eq. (3)).
--   * `IsCovariant U U' E` — `E ∘ 𝒰_g = 𝒰'_g ∘ E` for all `g` (a G-covariant map).
--   * `IsAchievableRate U U' ρ ρ' r` — `r > 0` and there are G-covariant channels
--     `E_n : L((ℂ^d)^{⊗n}) → L((ℂ^{d'})^{⊗⌊rn⌋})` (collective action `U^{⊗n}`, `U'^{⊗⌊rn⌋}`) with
--     `‖E_n(ρ^{⊗n}) − ρ'^{⊗⌊rn⌋}‖₁ → 0` (Eq. (2)).
--   * `convRate U U' ρ ρ'` — `R(ρ → ρ')`, the supremum of the achievable rates, in `[0, ∞]`
--     (`0` when no rate is achievable, `⊤` when the achievable rates are unbounded).
--   * `supRatio A B = sup{r ≥ 0 : A ≥ r B}` in `[0, ∞]` (Loewner order of complex Hermitian matrices).
--
--   **Formalization Note.** Channels are `ℂ`-linear CPTP maps, the published
--   `WildeQIT.EntBreaking.IsQuantumChannel`. The rate and every `sup{r ≥ 0 : …}` take values in
--   `ℝ≥0∞`: the supremum of an empty set is `0`, of an unbounded set `⊤`.
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Section II A, pp. 2-3, Eqs. (1)-(3); SM p. 1

import Mathlib
import Definitions.hex_f5.hex_95.Def_WildeQIT_EntBreaking_IsQuantumChannel
import Definitions.hex_17.hex_00.Def_ShadowTomography_UpperBound_tensorPow

/-!
# Resource theory of asymmetry: states, representations, covariant channels, conversion rate

K. Yamaguchi, H. Tajima, *Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric
Tensors*, arXiv:2609.11926v3, Section II A (pp. 2-3, Eqs. (1)-(3)) and SM p. 1 (PDF 11).

* `IsState ρ` — a density matrix (positive semidefinite, trace one) on `ℂ^d`, `d` a finite type.
* `A^{⊗n}` is the published `ShadowTomography.UpperBound.tensorPow A n` on `(ℂ^d)^{⊗n}`, indexed by
  `Fin n → d` (entries `Π_k A_{x_k y_k}`).
* `traceNorm A` — `‖A‖₁ = Tr √(A†A)`; `opNorm A` — the operator norm `sup_{‖v‖=1} ‖Av‖`;
  `opNormRect A` — the same for a rectangular matrix.
* `IsProjUnitaryRep U` — `U(g)` unitary and `U(g₂)U(g₁) = ω(g₂,g₁) U(g₂g₁)` with `|ω| = 1`;
  `IsUnitaryRep U` — the nonprojective case `ω ≡ 1`.
* `conjAct U g ρ = U(g) ρ U(g)†` (the paper's `𝒰_g(ρ)`), `Sym U ρ = {g | 𝒰_g(ρ) = ρ}` (Eq. (3)).
* `IsCovariant U U' E` — `E ∘ 𝒰_g = 𝒰'_g ∘ E` for all `g` (a G-covariant map).
* `IsAchievableRate U U' ρ ρ' r` — `r > 0` and there are G-covariant channels
  `E_n : L((ℂ^d)^{⊗n}) → L((ℂ^{d'})^{⊗⌊rn⌋})` (collective action `U^{⊗n}`, `U'^{⊗⌊rn⌋}`) with
  `‖E_n(ρ^{⊗n}) − ρ'^{⊗⌊rn⌋}‖₁ → 0` (Eq. (2)).
* `convRate U U' ρ ρ'` — `R(ρ → ρ')`, the supremum of the achievable rates, in `[0, ∞]`
  (`0` when no rate is achievable, `⊤` when the achievable rates are unbounded).
* `supRatio A B = sup{r ≥ 0 : A ≥ r B}` in `[0, ∞]` (Loewner order of complex Hermitian matrices).

**Formalization Note.** Channels are `ℂ`-linear CPTP maps, the published
`WildeQIT.EntBreaking.IsQuantumChannel`. The rate and every `sup{r ≥ 0 : …}` take values in
`ℝ≥0∞`: the supremum of an empty set is `0`, of an unbounded set `⊤`.
-/

noncomputable section

open Matrix Filter
open scoped ComplexOrder Topology ENNReal

namespace SymBreakQGT

/-- A density matrix: positive semidefinite with unit trace. -/
def IsState {d : Type} [Fintype d] (ρ : Matrix d d ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The trace norm `‖A‖₁ = Tr √(A†A)`, the sum of the singular values of `A`. -/
def traceNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℂ) : ℝ :=
  ∑ i, Real.sqrt ((isHermitian_conjTranspose_mul_self A).eigenvalues i)

/-- The operator norm `‖A‖ = sup_{‖v‖ = 1} ‖A v‖` (Euclidean norm on `ℂ^n`). -/
def opNorm {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖

/-- The operator norm of a rectangular matrix `A : ℂ^n → ℂ^m` (Euclidean norms). -/
def opNormRect {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℂ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖

/-- A projective unitary representation: unitary `U(g)` with
`U(g₂) U(g₁) = ω(g₂, g₁) U(g₂ g₁)` for a function `ω` of modulus one (p. 2). -/
def IsProjUnitaryRep {G : Type*} [Group G] {d : Type} [Fintype d] [DecidableEq d]
    (U : G → Matrix d d ℂ) : Prop :=
  (∀ g, U g ∈ Matrix.unitaryGroup d ℂ) ∧
    ∃ ω : G → G → ℂ, (∀ g₁ g₂, ‖ω g₂ g₁‖ = 1) ∧ ∀ g₁ g₂, U g₂ * U g₁ = ω g₂ g₁ • U (g₂ * g₁)

/-- A (nonprojective) unitary representation: `ω ≡ 1` (p. 2). -/
def IsUnitaryRep {G : Type*} [Group G] {d : Type} [Fintype d] [DecidableEq d]
    (U : G → Matrix d d ℂ) : Prop :=
  (∀ g, U g ∈ Matrix.unitaryGroup d ℂ) ∧ ∀ g₁ g₂, U g₂ * U g₁ = U (g₂ * g₁)

/-- The conjugate action `𝒰_g(X) = U(g) X U(g)†`. -/
def conjAct {G : Type*} {d : Type} [Fintype d] (U : G → Matrix d d ℂ) (g : G)
    (X : Matrix d d ℂ) : Matrix d d ℂ :=
  U g * X * (U g)ᴴ

/-- The symmetry subgroup `Sym_G(ρ) = {g ∈ G : 𝒰_g(ρ) = ρ}` (Eq. (3)). -/
def Sym {G : Type*} {d : Type} [Fintype d] (U : G → Matrix d d ℂ) (ρ : Matrix d d ℂ) : Set G :=
  {g | conjAct U g ρ = ρ}

/-- G-covariance of a linear map: `E ∘ 𝒰_g = 𝒰'_g ∘ E` for every `g ∈ G` (p. 2). -/
def IsCovariant {G : Type*} {d d' : Type} [Fintype d] [Fintype d']
    (U : G → Matrix d d ℂ) (U' : G → Matrix d' d' ℂ)
    (E : Matrix d d ℂ →ₗ[ℂ] Matrix d' d' ℂ) : Prop :=
  ∀ g X, E (conjAct U g X) = conjAct U' g (E X)

/-- The collective action `U(g)^{⊗n}` on `n` copies. -/
def collective {G : Type*} {d : Type} (U : G → Matrix d d ℂ) (n : ℕ) (g : G) :
    Matrix (Fin n → d) (Fin n → d) ℂ :=
  ShadowTomography.UpperBound.tensorPow (U g) n

/-- `r` is an achievable rate for `ρ → ρ'` (Eq. (2)): `r > 0` and there are G-covariant channels
`E_n` from `n` copies of the input to `⌊rn⌋` copies of the output with
`‖E_n(ρ^{⊗n}) − ρ'^{⊗⌊rn⌋}‖₁ → 0`. -/
def IsAchievableRate {G : Type*} {d d' : Type} [Fintype d] [DecidableEq d] [Fintype d']
    [DecidableEq d'] (U : G → Matrix d d ℂ) (U' : G → Matrix d' d' ℂ)
    (ρ : Matrix d d ℂ) (ρ' : Matrix d' d' ℂ) (r : ℝ) : Prop :=
  0 < r ∧ ∃ E : ∀ n : ℕ, Matrix (Fin n → d) (Fin n → d) ℂ →ₗ[ℂ]
      Matrix (Fin ⌊r * n⌋₊ → d') (Fin ⌊r * n⌋₊ → d') ℂ,
    (∀ n, WildeQIT.EntBreaking.IsQuantumChannel (E n)) ∧
    (∀ n, IsCovariant (collective U n) (collective U' ⌊r * n⌋₊) (E n)) ∧
    Tendsto (fun n : ℕ => traceNorm (E n (ShadowTomography.UpperBound.tensorPow ρ n) - ShadowTomography.UpperBound.tensorPow ρ' ⌊r * n⌋₊)) atTop (𝓝 0)

/-- The optimal asymptotic conversion rate `R(ρ → ρ')`: the supremum of all achievable rates,
in `[0, ∞]` (`0` if none is achievable). -/
def convRate {G : Type*} {d d' : Type} [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']
    (U : G → Matrix d d ℂ) (U' : G → Matrix d' d' ℂ) (ρ : Matrix d d ℂ) (ρ' : Matrix d' d' ℂ) :
    ℝ≥0∞ :=
  sSup {x : ℝ≥0∞ | ∃ r : ℝ, IsAchievableRate U U' ρ ρ' r ∧ x = ENNReal.ofReal r}

/-- `sup{r ≥ 0 : A ≥ r B}` in `[0, ∞]`, with `≥` the Loewner order of complex matrices
(`A − r B` positive semidefinite). -/
def supRatio {p : Type*} [Fintype p] (A B : Matrix p p ℂ) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 ≤ r ∧ (A - (r : ℂ) • B).PosSemidef), ENNReal.ofReal r

/-- `sup{r ≥ 0 : ∀ q ∈ [1/2, 1], A_q ≥ r B_q}` in `[0, ∞]` for two matrix families indexed by `q`. -/
def supRatioFamily {p : Type*} [Fintype p] (A B : ℝ → Matrix p p ℂ) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 ≤ r ∧ ∀ q ∈ Set.Icc (1 / 2 : ℝ) 1, (A q - (r : ℂ) • B q).PosSemidef),
    ENNReal.ofReal r

end SymBreakQGT


