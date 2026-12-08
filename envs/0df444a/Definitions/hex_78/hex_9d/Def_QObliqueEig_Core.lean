-- Prove2me | Definitions.hex_78.hex_9d.Def_QObliqueEig_Core
-- name    : QObliqueEig_Core
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:55.906425+00:00
-- url     : https://prove2.me/theorems/789d9e68-8910-5a10-86c0-ae77d97db1ad
-- title:
--   Matrix analysis: spectral norm, holomorphic calculus, Riesz projectors, restricted compressions, spectral sets, numerical range, DFT of the resolvent, preconditioner
-- statement:
--   A square matrix $A\in\mathbb C^{n\times n}$ acts on $\mathbb C^n$ with the standard inner product; $\|\cdot\|$ is the spectral norm (`specNorm`), and `endNorm` is the operator norm of an endomorphism of a finite-dimensional subspace with the inherited norm.
--
--   - **Holomorphic functional calculus** (`holCalc`, `matFun`, `endFun`): $g(a)=p(a)$ for any polynomial $p$ with $p^{(k)}(\mu)=g^{(k)}(\mu)$ for every $\mu\in\mathrm{Spec}(a)$ and $k<m$ ($m$ the dimension); for $g$ analytic on an open set containing the spectrum this is the Riesz–Dunford calculus.
--   - **Riesz projectors**: `rieszCircle A` $=\frac1{2\pi i}\oint_{|z|=1}(zI-A)^{-1}dz$ (37); `rieszCurve γ A` $=\frac1{2\pi i}\int_\gamma(zI-A)^{-1}dz$ (33) for a closed Lipschitz curve $\gamma:[0,1]\to\mathbb C$ (`IsLoop`), with `windingNumber`; `spectralProj A s` is the spectral projector onto $\bigoplus_{\lambda\in\mathrm{Spec}(A)\cap s}\mathcal H_\lambda$ along the other generalized eigenspaces (the Riesz projector of the region $s$, cf. Lemma 1), computed as $g(A)$ for the indicator $g$ of $s$.
--   - **Compressions** (p. 22): $\mathcal H_{\rm in}=\mathrm{Im}\,\Pi$, $\mathcal H_{\rm out}=\mathrm{Im}(I-\Pi)$; `inRestr A Π` and `outRestr A Π` are the restrictions of $A$ to them, `outRestrInv` the inverse of the latter; `outInv A Π` $=(A(I-\Pi)+\Pi)^{-1}(I-\Pi)$ is $A_{\rm out}^{-1}$ extended by zero on $\mathcal H_{\rm in}$.
--   - **Numerical range** `numRange T` $=\{\langle x,Tx\rangle:\|x\|=1\}$; **spectral set** (Definition 1) `IsSpectralSet K c T`: $K$ compact, $\mathrm{Spec}(T)\subseteq K$, $\|g(T)\|\le c\sup_K|g|$ for every $g$ analytic on an open set containing $K$.
--   - `HasSpectralSetsGap A Π c δ`: $A_{\rm in}$ and $A_{\rm out}^{-1}$ admit spectral sets with constant $c$ inside $\{|z|\le1-\delta\}$ (51); `NumRangeGap` is (47); `IsDiagWithCond T κ`/`BlocksDiag` is (48) with condition numbers at most $\kappa$; `EigGapLB A δ` is $\delta\le\min_\lambda||\lambda|-1|$.
--   - $\omega_n=e^{2\pi i/n}$, `dftRes A n m` $=S_m$ (65), `fourierRes A k` $=C_k$ (67); `precM` $=M$ (60), `qftI` $=\mathrm{QFT}\otimes I$, `scaleI n N t` $=T\otimes I$ (84).
--   - `halfPlaneMap` $f(z)=(z-1)^2/(z+1)^2$ (102); `rhp` the open right half-plane; `HalfPlaneSets` is (107); `EnclosesSplit`, `IsSeparatingMap` (96) and `MapGap` (98) are the hypotheses of Appendix C; `hamiltonianMatrix`, `sylvesterAug`, `colBlock1/2`, `riccatiSol` $=-\Pi_2^+\Pi_1$, `pinv` (Moore–Penrose, by the four Penrose equations) and `IsSvalLowerBound σ M` ($\sigma\le$ every nonzero singular value) serve Corollaries 18–19.
--
--   **Formalization Note** Matrix inverses inside integrals and sums are of matrices that are invertible under the hypotheses of every theorem that uses them; `restrictEnd` returns `0` on a non-invariant subspace, which never occurs (Riesz projectors commute with $A$). `Ring.inverse` is applied only to the restriction of $A$ to $\mathcal H_{\rm out}$ (invertible) and to $A_{\rm out}-z_0I$ (invertible in Corollary 17). The normalisation $c\ge1$ of Definition 1 is a hypothesis of each theorem.
-- source:
--   arXiv:2609.40254v1, Appendix A.1 (32)–(33) p. 19; (37) p. 20; (46)–(48) p. 21; Definition 1 and (51) p. 22; (60) p. 23; (65), (67) p. 25; (84) p. 28; (96) p. 31; (102) p. 32; (107) p. 33; pp. 36–37

import Mathlib

open scoped Matrix InnerProductSpace

/-!
# Matrix analysis for *Quantum oblique eigenprojection*

Definitions of the mission *Quantum oblique eigenprojection* (Dalzell and Su,
arXiv:2609.40254v1, Appendices A–D, pp. 19–37). A square matrix `A : Matrix n n ℂ` acts on
`ℂ^n = EuclideanSpace ℂ n` with the standard inner product; `‖·‖` is the spectral norm.

* `specNorm M` — spectral (`ℓ²` operator) norm of a rectangular matrix; `endNorm T` — operator
  norm of an endomorphism of a finite-dimensional normed space (used for restrictions to
  invariant subspaces with the inherited inner product), `vnorm v` — Euclidean norm of a vector.
* `holCalc m g a` — holomorphic functional calculus by Hermite interpolation: `g(a) = p(a)` for any
  polynomial `p` with `p^{(k)}(μ) = g^{(k)}(μ)` for every `μ ∈ Spec(a)` and `k < m`
  (Higham, *Functions of Matrices*, Def. 1.4); `matFun g A = holCalc (card n) g A` for matrices,
  `endFun g T = holCalc (finrank V) g T` for endomorphisms. For `g` analytic on an open set
  containing the spectrum this is the Riesz–Dunford calculus (p. 11, (25); p. 31).
* `rieszCircle A = (1/2πi)∮_{|z|=1}(zI − A)⁻¹ dz` — the Riesz projector (37), p. 20.
* `IsLoop γ`, `windingNumber γ z`, `rieszCurve γ A = (1/2πi)∮_γ (zI − A)⁻¹ dz` — the Riesz
  projector (33), p. 19, for a closed Lipschitz curve `γ : [0,1] → ℂ`.
* `spectralProj A s` — the spectral projector onto `⊕_{λ ∈ Spec(A) ∩ s} H_λ` along
  `⊕_{λ ∈ Spec(A) \ s} H_λ` (the Riesz projector of a region `s`, by Lemma 1): `matFun` of the
  indicator of `s`.
* `rangeSub P`, `restrictEnd T W`, `inRestr A P = A|_{Im P}`, `outRestr A P = A|_{Im(I − P)}` —
  the compressions `A_in`, `A_out` as operators on `H_in`, `H_out` (p. 22); the inverse of `A_out` on
  `H_out` is `Ring.inverse (outRestr A P)`; as a matrix extended by zero on `H_in` it is
  `outInv A P = (A(I − P) + P)⁻¹(I − P)` (p. 8, p. 26).
* `numRange T` — numerical range `{⟨x, Tx⟩ : ‖x‖ = 1}` (p. 21).
* `supNormOn K g = sup_{z ∈ K} |g z|`; `IsSpectralSet K c T` — Definition 1, p. 22, without the
  normalisation `c ≥ 1` (which every theorem states as a hypothesis on `c`).
* `HasSpectralSetsGap A P c δ` — the compressions `A_in` and `A_out⁻¹` admit spectral sets with
  constant `c` inside `{|z| ≤ 1 − δ}` (51), p. 22; `NumRangeGap A P δ` — assumption (47), p. 21;
  `IsDiagWithCond T κ` — `T = VΛV⁻¹` with an eigenbasis matrix `V` of condition number
  `‖V‖‖V⁻¹‖ ≤ κ` (48), p. 21.
* `omega n = e^{2πi/n}`, `dftRes A n m = S_m` (65), `fourierRes A k = C_k` (67), p. 25.
* `precM A n = M` (60), `qftI n = QFT ⊗ I`, `scaleI n t = T ⊗ I` (84), pp. 23–28.
* `IsMPInverse`, `pinv` — Moore–Penrose pseudoinverse; `IsSvalLowerBound σ M` — every nonzero
  singular value of `M` is at least `σ` (p. 36).
-/

noncomputable section

namespace QObliqueEig

/-! ## Norms -/

/-- The spectral (`ℓ²` operator) norm `‖M‖` of a rectangular complex matrix. -/
def specNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (M : Matrix m n ℂ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖

/-- Operator norm of an endomorphism of a finite-dimensional normed space (for a subspace of
`ℂ^n` with the inherited norm this is `sup {‖Tx‖ : x ∈ H, ‖x‖ ≤ 1}`). -/
def endNorm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) : ℝ :=
  ‖LinearMap.toContinuousLinearMap T‖

/-- Operator norm of a linear map between finite-dimensional normed spaces. -/
def linNorm {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (T : V →ₗ[ℂ] W) : ℝ :=
  ‖LinearMap.toContinuousLinearMap T‖

/-- Euclidean norm of a vector of `ℂ^n`. -/
def vnorm {n : Type*} [Fintype n] (v : n → ℂ) : ℝ :=
  Real.sqrt (∑ i, ‖v i‖ ^ 2)

/-! ## Holomorphic functional calculus -/

/-- Holomorphic functional calculus by Hermite interpolation in a complex algebra `R`:
`holCalc m g a = p(a)` for a polynomial `p` matching `g` and its derivatives of order `< m` at
every point of the spectrum of `a`. For `a` in a finite-dimensional algebra whose minimal
polynomial has root multiplicities at most `m`, all such `p` give the same `p(a)`, and a `p`
exists (Hermite interpolation), so the junk branch `0` is never used. For `g` analytic on an
open set containing the spectrum, `iteratedDeriv k g μ` is the `k`-th complex derivative and
`holCalc m g a` is the Riesz–Dunford value `g(a)`. -/
def holCalc {R : Type*} [Ring R] [Algebra ℂ R] (m : ℕ) (g : ℂ → ℂ) (a : R) : R := by
  classical
  exact if h : ∃ p : Polynomial ℂ, ∀ μ ∈ spectrum ℂ a, ∀ k < m,
      (Polynomial.derivative^[k] p).eval μ = iteratedDeriv k g μ
    then Polynomial.aeval a h.choose else 0

/-- `g(A)` for a square matrix `A` (multiplicities are at most the dimension). -/
def matFun {n : Type*} [Fintype n] [DecidableEq n] (g : ℂ → ℂ) (A : Matrix n n ℂ) :
    Matrix n n ℂ :=
  holCalc (Fintype.card n) g A

/-- `g(T)` for an endomorphism of a finite-dimensional complex vector space. -/
def endFun {V : Type*} [AddCommGroup V] [Module ℂ V] (g : ℂ → ℂ) (T : Module.End ℂ V) :
    Module.End ℂ V :=
  holCalc (Module.finrank ℂ V) g T

/-! ## Riesz projectors -/

/-- The Riesz projector (37) for the unit circle,
`Π_in = (1/2πi) ∮_{|z|=1} (zI − A)⁻¹ dz = (1/2π) ∫_0^{2π} (I − e^{−iθ}A)⁻¹ dθ` (entrywise). -/
def rieszCircle {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : Matrix n n ℂ :=
  fun i j => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    ∮ z in C(0, 1), (z • (1 : Matrix n n ℂ) - A)⁻¹ i j

/-- A closed curve `γ : [0,1] → ℂ`, Lipschitz on `[0,1]` (every piecewise `C¹` closed curve
is one). -/
def IsLoop (γ : ℝ → ℂ) : Prop :=
  (∃ K : NNReal, LipschitzOnWith K γ (Set.Icc 0 1)) ∧ γ 0 = γ 1

/-- Winding number `(1/2πi) ∫_γ dz/(z − w)` of the closed curve `γ` about `w`. -/
def windingNumber (γ : ℝ → ℂ) (w : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ t in (0 : ℝ)..1, deriv γ t / (γ t - w)

/-- The Riesz projector (33), `(1/2πi) ∫_γ (zI − A)⁻¹ dz`, along the closed curve `γ`
(entrywise). -/
def rieszCurve {n : Type*} [Fintype n] [DecidableEq n] (γ : ℝ → ℂ) (A : Matrix n n ℂ) :
    Matrix n n ℂ :=
  fun i j => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    ∫ t in (0 : ℝ)..1, deriv γ t * (γ t • (1 : Matrix n n ℂ) - A)⁻¹ i j

/-- The spectral projector of `A` onto `⊕_{λ ∈ Spec(A) ∩ s} H_λ` along `⊕_{λ ∈ Spec(A) \ s} H_λ`,
i.e. the Riesz projector of the region `s` (Lemma 1): `g(A)` for the indicator `g` of `s`
(Hermite interpolation of `g`, whose derivatives all vanish). -/
def spectralProj {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (s : Set ℂ) :
    Matrix n n ℂ := by
  classical
  exact matFun (s.indicator (fun _ => (1 : ℂ))) A

/-! ## Compressions restricted to invariant subspaces -/

/-- The image `Im P ⊆ ℂ^n` of a matrix, as a subspace of `EuclideanSpace ℂ n`. -/
def rangeSub {n : Type*} [Fintype n] [DecidableEq n] (P : Matrix n n ℂ) :
    Submodule ℂ (EuclideanSpace ℂ n) :=
  LinearMap.range (Matrix.toEuclideanLin P)

/-- `H_in = Im P`. -/
def inSub {n : Type*} [Fintype n] [DecidableEq n] (P : Matrix n n ℂ) :
    Submodule ℂ (EuclideanSpace ℂ n) :=
  rangeSub P

/-- `H_out = Im(I − P)`. -/
def outSub {n : Type*} [Fintype n] [DecidableEq n] (P : Matrix n n ℂ) :
    Submodule ℂ (EuclideanSpace ℂ n) :=
  rangeSub (1 - P)

/-- The restriction `T|_W` of `T` to a subspace `W` (`0` if `W` is not `T`-invariant; every use
is on an invariant subspace). -/
def restrictEnd {V : Type*} [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V)
    (W : Submodule ℂ V) : Module.End ℂ W := by
  classical
  exact if h : ∀ x ∈ W, T x ∈ W then T.restrict h else 0

/-- `A_in`: the compression `AP` as an operator on `H_in = Im P`. -/
def inRestr {n : Type*} [Fintype n] [DecidableEq n] (A P : Matrix n n ℂ) :
    Module.End ℂ (inSub P) :=
  restrictEnd (Matrix.toEuclideanLin A) (inSub P)

/-- `A_out`: the compression `A(I − P)` as an operator on `H_out = Im(I − P)`. -/
def outRestr {n : Type*} [Fintype n] [DecidableEq n] (A P : Matrix n n ℂ) :
    Module.End ℂ (outSub P) :=
  restrictEnd (Matrix.toEuclideanLin A) (outSub P)

/-- `A_out⁻¹`: the inverse of the compression `A_out` on `H_out = Im(I − P)` (`Ring.inverse`; every
use is for an `A` whose restriction to `H_out` is invertible). -/
def outRestrInv {n : Type*} [Fintype n] [DecidableEq n] (A P : Matrix n n ℂ) :
    Module.End ℂ (outSub P) :=
  Ring.inverse (outRestr A P)

/-- `A_out⁻¹` as a matrix: the inverse of `A` on `H_out = Im(I − P)`, extended by zero on
`H_in = Im P`: `(A(I − P) + P)⁻¹(I − P)`. Its `k`-th power is `A_out^{−k}`. -/
def outInv {n : Type*} [Fintype n] [DecidableEq n] (A P : Matrix n n ℂ) : Matrix n n ℂ :=
  (A * (1 - P) + P)⁻¹ * (1 - P)

/-- No eigenvalue of `A` lies on the unit circle. -/
def NoUnitEig {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → z ∉ spectrum ℂ A

/-! ## Numerical range and spectral sets -/

/-- Numerical range `W(T) = {⟨x, Tx⟩ : ‖x‖ = 1}`. -/
def numRange {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (T : Module.End ℂ V) :
    Set ℂ :=
  {z | ∃ x : V, ‖x‖ = 1 ∧ ⟪x, T x⟫_ℂ = z}

/-- `sup_{z ∈ K} |g z|` (`0` for `K = ∅`). -/
def supNormOn (K : Set ℂ) (g : ℂ → ℂ) : ℝ :=
  sSup ((fun z => ‖g z‖) '' K)

/-- **Definition 1** (p. 22): `K` is a spectral set for `T` with constant `c`: `K` is compact,
contains `Spec(T)`, and `‖g(T)‖ ≤ c sup_{z ∈ K} |g(z)|` for every `g` analytic on an open set
containing `K`. (The paper's normalisation `c ≥ 1` is a hypothesis of each theorem.) -/
def IsSpectralSet {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (K : Set ℂ) (c : ℝ) (T : Module.End ℂ V) : Prop :=
  IsCompact K ∧ spectrum ℂ T ⊆ K ∧
    ∀ (g : ℂ → ℂ) (U : Set ℂ), IsOpen U → K ⊆ U → DifferentiableOn ℂ g U →
      endNorm (endFun g T) ≤ c * supNormOn K g

/-- (49)+(51), p. 22: the compressions `A_in` (on `Im P`) and `A_out⁻¹` (on `Im(I − P)`) admit
spectral sets `K_in`, `K_out` with constant `c`, both inside `{|z| ≤ 1 − δ}`. -/
def HasSpectralSetsGap {n : Type*} [Fintype n] [DecidableEq n] (A P : Matrix n n ℂ)
    (c δ : ℝ) : Prop :=
  ∃ Kin Kout : Set ℂ, IsSpectralSet (V := inSub P) Kin c (inRestr A P) ∧
    IsSpectralSet (V := outSub P) Kout c (outRestrInv A P) ∧
    Kin ⊆ Metric.closedBall 0 (1 - δ) ∧ Kout ⊆ Metric.closedBall 0 (1 - δ)

/-- Assumption (47), p. 21: `W(A_in), W(A_out⁻¹) ⊆ {|z| ≤ 1 − δ_num}`. -/
def NumRangeGap {n : Type*} [Fintype n] [DecidableEq n] (A P : Matrix n n ℂ) (δ : ℝ) : Prop :=
  numRange (V := inSub P) (inRestr A P) ⊆ Metric.closedBall 0 (1 - δ) ∧
    numRange (V := outSub P) (outRestrInv A P) ⊆ Metric.closedBall 0 (1 - δ)

/-- Diagonalizability with eigenbasis condition number (48), p. 21: `T = VΛV⁻¹` where
`V : ℂ^d → V` (`d = dim V`) maps the standard basis to eigenvectors of `T`, and
`‖V‖ ‖V⁻¹‖ ≤ κ`. -/
def IsDiagWithCond {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (T : Module.End ℂ V) (κ : ℝ) : Prop :=
  ∃ (e : EuclideanSpace ℂ (Fin (Module.finrank ℂ V)) ≃ₗ[ℂ] V)
    (d : Fin (Module.finrank ℂ V) → ℂ),
    (∀ i, T (e (EuclideanSpace.single i 1)) = d i • e (EuclideanSpace.single i 1)) ∧
    linNorm (e : EuclideanSpace ℂ (Fin (Module.finrank ℂ V)) →ₗ[ℂ] V) *
      linNorm (e.symm : V →ₗ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ V))) ≤ κ

/-! ## Abbreviations for the restricted compressions -/

/-- `W(A_in)`, the numerical range of `A_in` on `H_in = Im P`. -/
def numRangeIn {n : Type*} [Fintype n] [DecidableEq n] (A P : Matrix n n ℂ) : Set ℂ :=
  numRange (V := inSub P) (inRestr A P)

/-- `W(A_out)`, the numerical range of `A_out` on `H_out = Im(I − P)`. -/
def numRangeOut {n : Type*} [Fintype n] [DecidableEq n] (A P : Matrix n n ℂ) : Set ℂ :=
  numRange (V := outSub P) (outRestr A P)

/-- `Spec(A_in)`, the spectrum of `A_in` on `H_in`. -/
def specIn {n : Type*} [Fintype n] [DecidableEq n] (A P : Matrix n n ℂ) : Set ℂ :=
  spectrum ℂ (inRestr A P)

/-- `Spec(A_out)`, the spectrum of `A_out` on `H_out`. -/
def specOut {n : Type*} [Fintype n] [DecidableEq n] (A P : Matrix n n ℂ) : Set ℂ :=
  spectrum ℂ (outRestr A P)

/-- `A_in` and `A_out` (on `H_in`, `H_out`) admit spectral sets `K_in`, `K_out` with constant `c`
(49) — the hypothesis of Theorem 3 and Corollaries 16, 18, 19. -/
def HasSpectralSets {n : Type*} [Fintype n] [DecidableEq n] (A P : Matrix n n ℂ)
    (Kin Kout : Set ℂ) (c : ℝ) : Prop :=
  IsSpectralSet (V := inSub P) Kin c (inRestr A P) ∧
    IsSpectralSet (V := outSub P) Kout c (outRestr A P)

/-- `A_in` and `A_out` are diagonalizable with per-block eigenbasis condition numbers at most `κ`
(48): `κ_V = max(‖V_in‖‖V_in⁻¹‖, ‖V_out‖‖V_out⁻¹‖) ≤ κ`. -/
def BlocksDiag {n : Type*} [Fintype n] [DecidableEq n] (A P : Matrix n n ℂ) (κ : ℝ) : Prop :=
  IsDiagWithCond (V := inSub P) (inRestr A P) κ ∧ IsDiagWithCond (V := outSub P) (outRestr A P) κ

/-- `δ ≤ δ_eig = min_{λ ∈ Spec(A)} ||λ| − 1|` (48). -/
def EigGapLB {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (δ : ℝ) : Prop :=
  ∀ μ ∈ spectrum ℂ A, δ ≤ |‖μ‖ - 1|

/-- `A_in − z₀I` on `H_in` (Corollary 17). -/
def shiftIn {n : Type*} [Fintype n] [DecidableEq n] (A P : Matrix n n ℂ) (z₀ : ℂ) :
    Module.End ℂ (inSub P) :=
  inRestr A P - z₀ • 1

/-- `(A_out − z₀I)⁻¹` on `H_out` (Corollary 17). -/
def shiftOutInv {n : Type*} [Fintype n] [DecidableEq n] (A P : Matrix n n ℂ) (z₀ : ℂ) :
    Module.End ℂ (outSub P) :=
  Ring.inverse (outRestr A P - z₀ • 1)

/-! ## Fourier transforms of the resolvent and the preconditioned matrix -/

/-- `ω_n = e^{2πi/n}`. -/
def omega (n : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / n)

/-- The discrete Fourier transform (65) of the resolvent,
`S_m = (1/n) Σ_{j=0}^{n−1} ω_n^{jm} (I − ω_n^{−j} A)⁻¹` (for any integer `m`). -/
def dftRes {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (n : ℕ) (m : ℤ) : Matrix (Fin N) (Fin N) ℂ :=
  ((n : ℂ)⁻¹) • ∑ j : Fin n,
    (omega n ^ ((j : ℤ) * m)) • (1 - (omega n ^ (-(j : ℤ))) • A)⁻¹

/-- The continuous Fourier coefficients (67) of the resolvent,
`C_k = (1/2π) ∫_0^{2π} e^{ikθ} (I − e^{−iθ} A)⁻¹ dθ` (entrywise). -/
def fourierRes {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (k : ℤ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => (1 / (2 * (Real.pi : ℂ))) *
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp ((k : ℂ) * θ * Complex.I) *
        (1 - Complex.exp (-((θ : ℂ) * Complex.I)) • A)⁻¹ i j

/-- The block-diagonal matrix (60), `M = Σ_j |j⟩⟨j| ⊗ (I − ω_n^{−j} A)` on `ℂ^n ⊗ ℂ^N`. -/
def precM {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (n : ℕ) :
    Matrix (Fin n × Fin N) (Fin n × Fin N) ℂ :=
  fun p r => if p.1 = r.1 then (1 - (omega n ^ (-(p.1 : ℤ))) • A) p.2 r.2 else 0

/-- `QFT ⊗ I`, with `QFT|j⟩ = n^{−1/2} Σ_k ω_n^{jk} |k⟩` (p. 25). -/
def qftI (n N : ℕ) : Matrix (Fin n × Fin N) (Fin n × Fin N) ℂ :=
  fun p r => if p.2 = r.2 then ((Real.sqrt n : ℂ))⁻¹ * omega n ^ ((p.1 : ℕ) * (r.1 : ℕ)) else 0

/-- `T ⊗ I` with `T = t|0⟩⟨0| + Σ_{k ≥ 1} |k⟩⟨k|` (84). -/
def scaleI (n N : ℕ) (t : ℝ) : Matrix (Fin n × Fin N) (Fin n × Fin N) ℂ :=
  fun p r => if p = r then (if (p.1 : ℕ) = 0 then (t : ℂ) else 1) else 0

/-! ## Pseudoinverse and singular values -/

/-- `X` is the Moore–Penrose pseudoinverse of `M` (the four Penrose equations). -/
def IsMPInverse {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) (X : Matrix n m ℂ) :
    Prop :=
  M * X * M = M ∧ X * M * X = X ∧ (M * X)ᴴ = M * X ∧ (X * M)ᴴ = X * M

/-- The Moore–Penrose pseudoinverse `M⁺` (it exists and is unique for every complex matrix). -/
def pinv {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) : Matrix n m ℂ := by
  classical
  exact if h : ∃ X, IsMPInverse M X then h.choose else 0

/-- `σ ≤ Sval_min(M)`: every nonzero singular value of `M` is at least `σ`, i.e.
`σ ‖v‖ ≤ ‖Mv‖` for every `v ⊥ Ker M`. -/
def IsSvalLowerBound {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (σ : ℝ)
    (M : Matrix m n ℂ) : Prop :=
  ∀ v : EuclideanSpace ℂ n, (∀ w ∈ LinearMap.ker (Matrix.toEuclideanLin M), ⟪w, v⟫_ℂ = 0) →
    σ * ‖v‖ ≤ ‖Matrix.toEuclideanLin M v‖

/-! ## Separating maps and applications -/

/-- The half-plane map (102), `f(z) = (z − 1)²/(z + 1)²`, p. 32. -/
def halfPlaneMap (z : ℂ) : ℂ :=
  (z - 1) ^ 2 / (z + 1) ^ 2

/-- The open right half-plane `{z : ℜ z > 0}`. -/
def rhp : Set ℂ :=
  {z | 0 < z.re}

/-- Condition (107), p. 33, with normalization `α`:
`K_in ⊆ {ℜ z ≥ δ, |z| ≤ α}` and `K_out ⊆ {ℜ z ≤ −δ, |z| ≤ α}`. -/
def HalfPlaneSets (Kin Kout : Set ℂ) (δ α : ℝ) : Prop :=
  Kin ⊆ {z | δ ≤ z.re ∧ ‖z‖ ≤ α} ∧ Kout ⊆ {z | z.re ≤ -δ ∧ ‖z‖ ≤ α}

/-- The Hamiltonian matrix `J = [[P, −Q], [−R, −P†]]` of the Riccati equation (p. 36). -/
def hamiltonianMatrix {N : ℕ} (P Q R : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  Matrix.fromBlocks P (-Q) (-R) (-Pᴴ)

/-- The augmented matrix `K = [[A, C], [0, −B]]` of the Sylvester equation (p. 37). -/
def sylvesterAug {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  Matrix.fromBlocks A C 0 (-B)

/-- The first column block `Π₁` of `Π = [Π₁ Π₂]` (a `2N × N` matrix). -/
def colBlock1 {N : ℕ} (P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    Matrix (Fin N ⊕ Fin N) (Fin N) ℂ :=
  fun r j => P r (Sum.inl j)

/-- The second column block `Π₂` of `Π = [Π₁ Π₂]` (a `2N × N` matrix). -/
def colBlock2 {N : ℕ} (P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    Matrix (Fin N ⊕ Fin N) (Fin N) ℂ :=
  fun r j => P r (Sum.inr j)

/-- `X = −Π₂⁺ Π₁` for `Π = [Π₁ Π₂]` (p. 36). -/
def riccatiSol {N : ℕ} (P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  -(pinv (colBlock2 P) * colBlock1 P)

/-! ## Curves enclosing part of the spectrum and separating maps (Appendix C) -/

/-- `γ` is a closed (Lipschitz) curve disjoint from `Spec(A)` that encloses `Spec_in ⊆ Spec(A)`
(winding number `1` about each of its points) and excludes `Spec_out = Spec(A) \ Spec_in`
(winding number `0`) — the setting of (33) and Lemma 14, pp. 19 and 31. -/
def EnclosesSplit {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (Sin : Set ℂ)
    (γ : ℝ → ℂ) : Prop :=
  Sin ⊆ spectrum ℂ A ∧ IsLoop γ ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∉ spectrum ℂ A) ∧
    (∀ μ ∈ Sin, windingNumber γ μ = 1) ∧ (∀ μ ∈ spectrum ℂ A \ Sin, windingNumber γ μ = 0)

/-- (96), p. 31: `S_in`, `S_out` are disjoint open sets covering `Spec_in` and
`Spec_out = Spec(A) \ Spec_in`, and `f` is analytic on `S_in ∪ S_out` with `|f| < 1` on `S_in` and
`|f| > 1` on `S_out` (an analytic separating map). -/
def IsSeparatingMap {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (Sin : Set ℂ)
    (Uin Uout : Set ℂ) (f : ℂ → ℂ) : Prop :=
  IsOpen Uin ∧ IsOpen Uout ∧ Disjoint Uin Uout ∧ Sin ⊆ Uin ∧ spectrum ℂ A \ Sin ⊆ Uout ∧
    DifferentiableOn ℂ f (Uin ∪ Uout) ∧ (∀ w ∈ Uin, ‖f w‖ < 1) ∧ (∀ w ∈ Uout, 1 < ‖f w‖)

/-- (98), p. 31: `f` is analytic on an open set containing `K_in ∪ K_out`, `|f| ≤ 1 − δ_f` on
`K_in` and `|f| ≥ 1 + δ_f` on `K_out`. -/
def MapGap (f : ℂ → ℂ) (Kin Kout : Set ℂ) (δf : ℝ) : Prop :=
  (∃ U : Set ℂ, IsOpen U ∧ Kin ∪ Kout ⊆ U ∧ DifferentiableOn ℂ f U) ∧
    (∀ z ∈ Kin, ‖f z‖ ≤ 1 - δf) ∧ (∀ z ∈ Kout, 1 + δf ≤ ‖f z‖)

end QObliqueEig


