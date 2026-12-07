-- Prove2me | Definitions.hex_39.hex_32.Def_DaviesMFHeis_Davies
-- name    : DaviesMFHeis_Davies
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:11:53.704712+00:00
-- url     : https://prove2.me/theorems/39329656-d5dc-58dd-a152-86d7ebf35f01
-- title:
--   The Davies generator $\mathcal L_J$ of a finite jump family, the Metropolis weight, $T_J$, $\mathrm{ad}_A$, operator norm, and gaps / $\min\mathrm{spec}$ of restrictions
-- statement:
--   For a Hermitian operator $H$ on a finite-dimensional Hilbert space, a finite family of jump operators $J=\{A_a\}$ and a weight $\gamma:\mathbb R\to\mathbb R$, the **Davies generator** (Heisenberg picture, Definition 2.5) is
--
--   $$\mathcal L_J(X)=\sum_{\omega\in B(H)}\gamma(\omega)\sum_a\Big(A_a(\omega)^\dagger XA_a(\omega)-\tfrac12\{A_a(\omega)^\dagger A_a(\omega),X\}\Big),$$
--
--   where $B(H)=\mathrm{spec}(H)-\mathrm{spec}(H)$ and $A(\omega)=\sum_\lambda\Pi_{\lambda+\omega}A\Pi_\lambda$ (Eq. (2.10)). The paper uses the **Metropolis weight** $\gamma_M(\omega)=\min\{1,e^{-\beta\omega}\}$ (Eq. (2.11)). The module also defines
--
--   1. the completely positive map $T_J(X)=\sum_aA_a^\dagger XA_a$ (Eq. (B.2)) and $\mathrm{ad}_A(X)=[A,X]$;
--   2. the operator norm $\|A\|$ on $\mathbb C^\iota$ with the Euclidean norm;
--   3. for an endomorphism $\mathcal L$ and a subspace $V$: the eigenvalues of $\mathcal L|_V$ (eigenvalues of $\mathcal L$ with an eigenvector in $V$), the **gap** $\mathrm{gap}(\mathcal L|_V)$ = smallest nonzero eigenvalue of $-\mathcal L|_V$ (p. 6), $\min\mathrm{spec}(-\mathcal L|_V)$ = smallest eigenvalue (p. 11), $\mathrm{gap}(\mathcal L)=\mathrm{gap}(\mathcal L|_{\mathcal B(\mathcal H)})$, and the gap of a square matrix.
--
--   **Formalization Note** Bohr frequencies and components are the published `MFHeisGibbs.bohrFreqs`/`bohrComp`. The eigenvalue of $-\mathcal L$ attached to an eigenvalue $\mu$ of $\mathcal L$ is read as $-\mathrm{Re}\,\mu$ (the spectra of the paper's KMS self-adjoint generators are real). Gaps take values in `EReal`: the infimum over an empty set is $+\infty$ (e.g. $\min\mathrm{spec}$ on the zero subspace).
-- source:
--   arXiv:2607.21798v1, Definition 2.5 and Eq. (2.10)–(2.12), pp. 7–8; Eq. (B.2), p. 30; spectral gap p. 6; min spec p. 11

import Mathlib
import Definitions.hex_1a.hex_a4.Def_MFHeisGibbs_Bohr

open Matrix

/-!
# The Davies generator of a finite jump family, and restricted spectral quantities

Basso, Bergamaschi, Lin, Ragone, Stubbs, *Spectral Gap of the Davies Generator for the Mean-Field
Heisenberg Model*, arXiv:2607.21798v1, Section 2 (pp. 5–8): Eq. (2.10) Bohr components,
Eq. (2.11) Metropolis weight, Definition 2.5 / Eq. (2.12) Davies generator, Eq. (B.2) the map
`T_J`, p. 6 spectral gap, p. 11 `min spec`.

**Formalization Note.** Operators are complex matrices indexed by a finite type `ι`. The Bohr
frequencies `B(H) = spec(H) − spec(H)` and the components `A(ω) = ∑_λ Π_{λ+ω} A Π_λ` are the
published `MFHeisGibbs.bohrFreqs` / `MFHeisGibbs.bohrComp` of a Hermitian `H`. The weight `γ` is an
arbitrary real function; the paper uses the Metropolis weight `metropolis β`. Spectral quantities of a
restriction `L|_V` to an invariant subspace `V` are read through the eigenvectors of `L` lying in `V`;
the eigenvalue of `−L` attached to an eigenvalue `μ` of `L` is `−Re μ` (the eigenvalues are real for
the KMS self-adjoint generators of the paper). Values are in `EReal`, so the infimum over an empty set
of eigenvalues is `⊤` (e.g. `min spec` of the zero subspace).
-/

namespace DaviesMFHeis

/-- The Metropolis weight `γ_M(ω) = min{1, e^{−βω}}`, Eq. (2.11). -/
noncomputable def metropolis (β ω : ℝ) : ℝ := min 1 (Real.exp (-(β * ω)))

section Generator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The single-jump term `X ↦ A†XA − ½{A†A, X}` of Eq. (2.12). -/
noncomputable def dissipator (A : Matrix ι ι ℂ) : Module.End ℂ (Matrix ι ι ℂ) :=
  LinearMap.mulLeft ℂ Aᴴ ∘ₗ LinearMap.mulRight ℂ A
    - (1 / 2 : ℂ) • (LinearMap.mulLeft ℂ (Aᴴ * A) + LinearMap.mulRight ℂ (Aᴴ * A))

/-- The Davies generator `L_J` (Heisenberg picture) of a finite jump family `J = {A_a}` for the
Hermitian Hamiltonian `H` and weight `γ`, Definition 2.5, Eq. (2.12):
`L_J(X) = ∑_{ω ∈ B(H)} γ(ω) ∑_a (A_a(ω)† X A_a(ω) − ½{A_a(ω)† A_a(ω), X})`. -/
noncomputable def daviesGen {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (γ : ℝ → ℝ) {J : Type}
    [Fintype J] (A : J → Matrix ι ι ℂ) : Module.End ℂ (Matrix ι ι ℂ) :=
  ∑ ω ∈ MFHeisGibbs.bohrFreqs hH, (γ ω : ℂ) • ∑ a, dissipator (MFHeisGibbs.bohrComp hH (A a) ω)

/-- The completely positive map `T_J(X) = ∑_a A_a† X A_a`, Eq. (B.2). -/
def jumpTwirl {J : Type} [Fintype J] (A : J → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  ∑ a, (A a)ᴴ * X * A a

/-- The adjoint action `ad_A(X) = [A, X] = AX − XA`, as a linear map. -/
noncomputable def adL (A : Matrix ι ι ℂ) : Module.End ℂ (Matrix ι ι ℂ) :=
  LinearMap.mulLeft ℂ A - LinearMap.mulRight ℂ A

/-- The operator norm of a matrix acting on `ℂ^ι` with the Euclidean norm. -/
noncomputable def opNorm (A : Matrix ι ι ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) A‖

end Generator

section Spectral

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The eigenvalues of the restriction `L|_V`: the `μ` with an eigenvector `X ≠ 0` of `L` in `V`. -/
def eigsOn (L : Module.End ℂ M) (V : Submodule ℂ M) : Set ℂ :=
  {μ | ∃ X ∈ V, X ≠ 0 ∧ L X = μ • X}

/-- The spectral gap of `L|_V`: the smallest nonzero eigenvalue of `−L|_V`, p. 6 (`⊤` if there is
none). -/
noncomputable def gapOn (L : Module.End ℂ M) (V : Submodule ℂ M) : EReal :=
  sInf ((fun μ : ℂ => ((-μ.re : ℝ) : EReal)) '' (eigsOn L V \ {0}))

/-- `min spec(−L|_V)`: the smallest eigenvalue of `−L|_V`, p. 11 (`⊤` when `V = 0`). -/
noncomputable def minSpecOn (L : Module.End ℂ M) (V : Submodule ℂ M) : EReal :=
  sInf ((fun μ : ℂ => ((-μ.re : ℝ) : EReal)) '' eigsOn L V)

/-- The spectral gap `gap(L)`: the smallest nonzero eigenvalue of `−L`, p. 6. -/
noncomputable def gap (L : Module.End ℂ M) : EReal := gapOn L ⊤

end Spectral

/-- The spectral gap of a square complex matrix `L` (the smallest nonzero eigenvalue of `−L`). -/
noncomputable def matGap {κ : Type} [Fintype κ] [DecidableEq κ] (L : Matrix κ κ ℂ) : EReal :=
  gap (Matrix.toLin' L)

end DaviesMFHeis


