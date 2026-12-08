-- Prove2me | Definitions.hex_66.hex_0d.Def_MeloNoisyFermion_Basic
-- name    : MeloNoisyFermion_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:18:43.870484+00:00
-- url     : https://prove2.me/theorems/660d2d10-7d26-52a6-a096-09e5bf333988
-- title:
--   Parity, even states, correlation matrix (2), standard-form Gaussian states (4), pure Gaussian and convex-Gaussian states (Definition 1), trace norm
-- statement:
--   A system of $m$ fermionic modes acts on $\mathbb C^{2^m}$; operators are $2^m\times2^m$ complex matrices indexed by $\{0,1\}^m$. The Majorana operators $c_1,\dots,c_{2m}$ are the published Jordan–Wigner matrices (`FermiCap.Gaussian.majorana m (j-1)` is $c_j$); they are Hermitian with $\{c_j,c_k\}=2\delta_{jk}I$.
--
--   * The **parity** is $C_{\rm all}=i^m c_1c_2\cdots c_{2m}$. An operator is **even** if it commutes with $C_{\rm all}$. A **state** (density matrix) is positive semidefinite with trace $1$; an **even state** is an even density matrix.
--   * The **correlation matrix** of $\varrho$ is the real $2m\times2m$ matrix $M_{ab}=\frac i2\operatorname{Tr}(\varrho[c_a,c_b])$ (Eq. (2)); the real part is taken, which is the value for Hermitian $\varrho$.
--   * `blockForm λ` is $\bigoplus_{k=1}^m\begin{pmatrix}0&\lambda_k\\-\lambda_k&0\end{pmatrix}$ (Eq. (3)).
--   * For a real $2m\times 2m$ matrix $R$ and $\lambda\in\mathbb R^m$, the **standard form** (4) is $\varrho=2^{-m}\prod_{k=1}^m(I+i\lambda_k\tilde c_{2k-1}\tilde c_{2k})$ with $\tilde c=R^Tc$, i.e. $\tilde c_a=\sum_bR_{ba}c_b$.
--   * $\varrho$ is a **Gaussian state** if it has the standard form with $R\in SO(2m)$ and $\lambda\in[-1,1]^m$; a **pure Gaussian state** if moreover $\lambda\in\{-1,1\}^m$ (both parities occur).
--   * $\varrho$ has a **Gaussian decomposition with $k$ terms** if $\varrho=\sum_{j=1}^kw_j\sigma_j$ with $w_j\ge0$, $\sum_jw_j=1$ and every $\sigma_j$ pure Gaussian; it is **convex-Gaussian** (Definition 1) if it has one for some $k$.
--   * The **trace norm** $\|X\|_1$ is the sum of the singular values of $X$.
--
--   **Formalization Note.** The paper's index pair $(c_{2k-1},c_{2k})$, $k=1,\dots,m$, is the 0-based pair $(2k',2k'+1)$ with $k'=k-1$. The factors of the standard form commute; the product is taken in increasing $k$. Even operators are defined by commutation with $C_{\rm all}$, which on the full matrix algebra is equivalent to Eq. (1). Gaussian states use the closed box $\lambda\in[-1,1]^m$ of the standard form, so pure Gaussian states are included (the $K\exp(\cdots)$ form of p. 3 gives only full-rank ones). Convex-Gaussian means a finite convex combination, as in Definition 1.
-- source:
--   de Melo, Ćwikliński, Terhal, The Power of Noisy Fermionic Quantum Computation, arXiv:1208.5334v3, Sec. 2, Eqs. (1)–(4), pp. 3–4; Definition 1, p. 5

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana

open Matrix
open scoped ComplexOrder

namespace MeloNoisyFermion

open FermiCap.Gaussian

/-!
# Majorana operators, parity, even states, the correlation matrix, Gaussian, pure Gaussian and
# convex-Gaussian states, and the trace norm

de Melo, Ćwikliński, Terhal, *The Power of Noisy Fermionic Quantum Computation*,
arXiv:1208.5334v3, Sec. 2 (pp. 3–4, Eqs. (1)–(4)) and Sec. 3 (p. 5, Definition 1).

`m` fermionic modes act on the `2^m`-dimensional space `ℂ^{{0,1}^m}`; operators are
`Op m = Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ`. The Majorana operators are the published
Jordan–Wigner matrices `FermiCap.Gaussian.majorana m p`, `p = 0, …, 2m − 1`:
the paper's `c_j` (`j = 1, …, 2m`) is index `j − 1`, so the paper's pair `(c_{2k−1}, c_{2k})`
(`k = 1, …, m`) is the 0-based pair `(2k', 2k' + 1)` with `k' = k − 1 : Fin m`
(`pairFst k'`, `pairSnd k'`). They are Hermitian with `{c_j, c_k} = 2 δ_{jk} I`; every statement of
the paper is invariant under the choice of such a representation.
-/

/-- The paper's `c_{2k−1}` as a 0-based Majorana index: `2k'` for `k' = k − 1 : Fin m`. -/
def pairFst {m : ℕ} (k : Fin m) : Fin (2 * m) := ⟨2 * k.val, by omega⟩

/-- The paper's `c_{2k}` as a 0-based Majorana index: `2k' + 1` for `k' = k − 1 : Fin m`. -/
def pairSnd {m : ℕ} (k : Fin m) : Fin (2 * m) := ⟨2 * k.val + 1, by omega⟩

/-- The fermionic number-parity operator `C_all = i^m c_1 c_2 ⋯ c_{2m}` (p. 3), the product taken
in increasing index order. -/
noncomputable def parityOp (m : ℕ) : Op m :=
  (Complex.I ^ m) • (List.ofFn (majorana m)).prod

/-- An **even operator** (Eq. (1), p. 3): `X` commutes with the parity `C_all`. For operators on
the `2^m`-dimensional space this is equivalent to `X` being a linear combination of products of an
even number of Majorana operators. -/
def IsEvenOp {m : ℕ} (X : Op m) : Prop :=
  X * parityOp m = parityOp m * X

/-- A **state** (density matrix): positive semidefinite with trace one. -/
def IsDensity {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- An **even state**: a density matrix that is an even operator (p. 3). -/
def IsEvenState {m : ℕ} (ρ : Op m) : Prop :=
  IsDensity ρ ∧ IsEvenOp ρ

/-- The **correlation matrix** (Eq. (2), p. 3): `M_ab = (i/2) Tr(ρ [c_a, c_b])`, `a, b = 1, …, 2m`
(0-based here). For Hermitian `ρ` the value is real; the real part is taken. -/
noncomputable def corrMatrix {m : ℕ} (ρ : Op m) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  fun a b => ((Complex.I / 2) *
    (ρ * (majorana m a * majorana m b - majorana m b * majorana m a)).trace).re

/-- The block form `⊕_{k=1}^m [[0, λ_k], [−λ_k, 0]]` of Eq. (3): entry `(2k', 2k'+1)` is `λ_k`,
entry `(2k'+1, 2k')` is `−λ_k`, all other entries are `0`. -/
def blockForm {m : ℕ} (lam : Fin m → ℝ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  fun a b =>
    if h : a.val / 2 = b.val / 2 then
      (if a.val % 2 = 0 ∧ b.val % 2 = 1 then lam ⟨a.val / 2, by omega⟩
       else if a.val % 2 = 1 ∧ b.val % 2 = 0 then -lam ⟨a.val / 2, by omega⟩
       else 0)
    else 0

/-- The rotated Majorana operators `c̃ = Rᵀ c`, i.e. `c̃_a = Σ_b R_{ba} c_b` (p. 4). -/
noncomputable def rotMaj {m : ℕ} (R : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) (a : Fin (2 * m)) :
    Op m :=
  ∑ b, ((R b a : ℝ) : ℂ) • majorana m b

/-- The **standard form** (4) of a fermionic Gaussian state (p. 4):
`ρ = 2^{−m} ∏_{k=1}^m (I + i λ_k c̃_{2k−1} c̃_{2k})`, `c̃ = Rᵀ c`. The factors commute; the product is
taken in increasing `k`. -/
noncomputable def gaussState {m : ℕ} (R : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) (lam : Fin m → ℝ) :
    Op m :=
  ((2 : ℂ) ^ m)⁻¹ • (List.ofFn fun k : Fin m =>
    (1 + (Complex.I * (lam k : ℂ)) • (rotMaj R (pairFst k) * rotMaj R (pairSnd k)))).prod

/-- A **fermionic Gaussian state** (pp. 3–4): the standard form (4) with `R ∈ SO(2m)` and
`λ ∈ [−1, 1]^m` (closed interval, so the pure states are included). -/
def IsGaussian {m : ℕ} (ρ : Op m) : Prop :=
  ∃ R ∈ Matrix.specialOrthogonalGroup (Fin (2 * m)) ℝ, ∃ lam : Fin m → ℝ,
    (∀ k, |lam k| ≤ 1) ∧ ρ = gaussState R lam

/-- A **pure Gaussian state** (p. 4): the standard form (4) with `R ∈ SO(2m)` and
`λ ∈ {−1, 1}^m`. Both parities occur (the sign pattern of `λ` is arbitrary). -/
def IsPureGaussian {m : ℕ} (ρ : Op m) : Prop :=
  ∃ R ∈ Matrix.specialOrthogonalGroup (Fin (2 * m)) ℝ, ∃ lam : Fin m → ℝ,
    (∀ k, lam k = 1 ∨ lam k = -1) ∧ ρ = gaussState R lam

/-- `ρ` is a convex combination of exactly `k` pure Gaussian states:
`ρ = Σ_{j<k} w_j σ_j`, `w_j ≥ 0`, `Σ_j w_j = 1`, every `σ_j` pure Gaussian. -/
def HasGaussDecomp {m : ℕ} (k : ℕ) (ρ : Op m) : Prop :=
  ∃ (w : Fin k → ℝ) (σ : Fin k → Op m), (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧
    (∀ j, IsPureGaussian (σ j)) ∧ ρ = ∑ j, ((w j : ℝ) : ℂ) • σ j

/-- **Definition 1** (Convex-Gaussian, p. 5): `ρ = Σ_i p_i σ_i`, a finite convex combination of
pure Gaussian states. -/
def IsConvexGaussian {m : ℕ} (ρ : Op m) : Prop :=
  ∃ k : ℕ, HasGaussDecomp k ρ

/-- The **trace norm** `‖X‖₁ = Tr |X| = Σ_i s_i(X)`, the sum of the singular values (square roots
of the eigenvalues of `X† X`). -/
noncomputable def traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) : ℝ :=
  ∑ i, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues i)

end MeloNoisyFermion


