-- Prove2me | Definitions.hex_b5.hex_4a.Def_PurifMetrology_purification
-- name    : PurifMetrology_purification
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:52.785179+00:00
-- url     : https://prove2.me/theorems/b54a0b30-e329-55e3-92e9-167116c77f7f
-- title:
--   Eq. (6) and Theorem 1 — the parameterized purification $\psi_{\theta,\varphi}$ with environmental nuisance parameters
-- statement:
--   Parameters ϕ = (θ, φ) ∈ ℝ^{m+k} (Eq. (9), k = r² − 1) are elements of EuclideanSpace ℝ (Fin m ⊕ Fin k): the inl indices are θ (the first m), the inr indices are φ.
--
--   The environment data of Theorem 1 (IsEnvBasis Ω f H): Ω ⊆ ℝ^{r²−1} is open and bounded; for every φ ∈ Ω, {|f_j,φ⟩}_{j≤r} is an orthonormal basis of H_E = ℂ^r; at every φ ∈ Ω the partial derivatives of |f_j,φ⟩ exist and ∂/∂φ_i |f_j,φ⟩ = −i H_i,φ |f_j,φ⟩; and {H_i,φ}_{i=1}^{r²−1} is a basis of the traceless Hermitian operators on H_E (each H_i,φ Hermitian and traceless, the family ℝ-linearly independent).
--
--   The purification of Eq. (6) is |ψ_θ,φ⟩ = Σ_{j≤r} √λ_j,θ |e_j,θ⟩_S |f_j,φ⟩_E ∈ ℂ^d ⊗ ℂ^r, and the pure-state family is ϕ = (θ, φ) ↦ ψ_θ,φ = |ψ_θ,φ⟩⟨ψ_θ,φ|. W* = diag(W, 0) has W in the θ–θ block and zero elsewhere.
--
--   **Formalization Note** As on the page, only the partial derivatives of |f_j,φ⟩ are assumed (Mathlib's HasLineDerivAt in each coordinate direction); partial derivatives throughout the mission are lineDeriv along the coordinate directions. Since H_E has real dimension r² − 1 of traceless Hermitian operators, linear independence of r² − 1 of them is the same as being a basis.
-- source:
--   arXiv:2605.03975v3, Eq. (6), p. 2; Theorem 1 and Eq. (9), p. 3

import Mathlib
import Definitions.hex_37.hex_22.Def_PurifMetrology_qfim

/-!
# The parameterized purification `ψ_{θ,φ}` of Eq. (6) and Theorem 1

Sisi Zhou, *Quantum metrology of mixed states via purification*, arXiv:2605.03975v3, Eq. (6),
p. 2, Theorem 1 and Eq. (9), p. 3.

`|ψ_{θ,φ}⟩ = Σ_{j ≤ r} √λ_{j,θ} |e_{j,θ}⟩_S |f_{j,φ}⟩_E ∈ ℂ^d ⊗ ℂ^r` (vectors indexed by
`Fin d × Fin r`), with nuisance parameters `φ ∈ Ω ⊆ ℝ^{r²−1}` and `ψ_{θ,φ} = |ψ_{θ,φ}⟩⟨ψ_{θ,φ}|`.
All parameters `ϕ = (θ, φ) ∈ ℝ^{m*}`, `m* = m + r² − 1`, live in `EuclideanSpace ℝ (Fin m ⊕ Fin k)`
(`k = r² − 1`): the `inl` indices are the first `m` (θ), the `inr` indices the rest (φ), so the
norm is the Euclidean norm of `ℝ^{m+k}`.
-/

namespace PurifMetrology

open Matrix

variable {m k d r : ℕ}

/-- `ϕ = (θ, φ) ∈ ℝ^{m+k}`, Eq. (9). -/
noncomputable def joinParam (θ : EuclideanSpace ℝ (Fin m)) (φ : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin m ⊕ Fin k) :=
  WithLp.toLp 2 (Sum.elim (WithLp.ofLp θ) (WithLp.ofLp φ))

/-- The `θ` part of `ϕ = (θ, φ)`. -/
noncomputable def thetaPart (ϕ : EuclideanSpace ℝ (Fin m ⊕ Fin k)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i => ϕ (Sum.inl i))

/-- The `φ` part of `ϕ = (θ, φ)`. -/
noncomputable def phiPart (ϕ : EuclideanSpace ℝ (Fin m ⊕ Fin k)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i => ϕ (Sum.inr i))

/-- The projector `|v⟩⟨v|`. -/
def proj {n : Type*} (v : n → ℂ) : Matrix n n ℂ := vecMulVec v (star v)

/-- The partial derivative `∂ v / ∂ x_i` of a vector-valued function of `x ∈ ℝ^ι`, entrywise: the
derivative of `t ↦ v(x + t e_i)` at `t = 0`. -/
noncomputable def pderivVec {ι n : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι → (n → ℂ)) (x : EuclideanSpace ℝ ι) (i : ι) : n → ℂ :=
  fun a => lineDeriv ℝ (fun y => v y a) x (EuclideanSpace.single i 1)

/-- The environment data of Theorem 1: `Ω ⊆ ℝ^{r²−1}` open and bounded; for every `φ ∈ Ω`,
`{|f_{j,φ}⟩}_{j ≤ r}` is an orthonormal basis of `H_E = ℂ^r` whose partial derivatives exist and
satisfy `∂/∂φ_i |f_{j,φ}⟩ = −i H_{i,φ} |f_{j,φ}⟩` (`HasLineDerivAt` in the coordinate direction `e_i`), and `{H_{i,φ}}_{i=1}^{r²−1}` is a basis of the traceless
Hermitian operators on `H_E` (Hermitian, traceless and `ℝ`-linearly independent; there are
`r² − 1` of them, the real dimension of that space). -/
structure IsEnvBasis (Ω : Set (EuclideanSpace ℝ (Fin (r ^ 2 - 1))))
    (f : Fin r → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → (Fin r → ℂ))
    (H : Fin (r ^ 2 - 1) → EuclideanSpace ℝ (Fin (r ^ 2 - 1)) → Matrix (Fin r) (Fin r) ℂ) :
    Prop where
  isOpen : IsOpen Ω
  isBounded : Bornology.IsBounded Ω
  orthonormal : ∀ φ ∈ Ω, ∀ j l, star (f j φ) ⬝ᵥ f l φ = if j = l then 1 else 0
  deriv_eq : ∀ φ ∈ Ω, ∀ i j a,
    HasLineDerivAt ℝ (fun φ' => f j φ' a) ((-Complex.I • (H i φ *ᵥ f j φ)) a) φ
      (EuclideanSpace.single i 1)
  hermitian : ∀ φ ∈ Ω, ∀ i, (H i φ).IsHermitian
  traceless : ∀ φ ∈ Ω, ∀ i, (H i φ).trace = 0
  linearIndependent : ∀ φ ∈ Ω, LinearIndependent ℝ (fun i => H i φ)

/-- The purification vector of Eq. (6):
`|ψ_{θ,φ}⟩ = Σ_{j<r} √λ_{j,θ} |e_{j,θ}⟩ ⊗ |f_{j,φ}⟩` (support indices `j < r ≤ d`). -/
noncomputable def purVec (hrd : r ≤ d) (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (f : Fin r → EuclideanSpace ℝ (Fin k) → (Fin r → ℂ))
    (θ : EuclideanSpace ℝ (Fin m)) (φ : EuclideanSpace ℝ (Fin k)) : Fin d × Fin r → ℂ :=
  fun p => ∑ j : Fin r,
    (Real.sqrt (lam (Fin.castLE hrd j) θ) : ℂ) * e (Fin.castLE hrd j) θ p.1 * f j φ p.2

/-- The pure-state family `ϕ = (θ, φ) ↦ ψ_{θ,φ} = |ψ_{θ,φ}⟩⟨ψ_{θ,φ}|` on `ℝ^{m+k}`. -/
noncomputable def purFamily (hrd : r ≤ d) (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (f : Fin r → EuclideanSpace ℝ (Fin k) → (Fin r → ℂ)) :
    EuclideanSpace ℝ (Fin m ⊕ Fin k) → Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ :=
  fun ϕ => proj (purVec hrd lam e f (thetaPart ϕ) (phiPart ϕ))

/-- `W* = diag(W, 0)`: `W` in the upper-left (θ, θ) block and zero elsewhere (Theorem 1). -/
def weightStar (W : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℝ :=
  Matrix.fromBlocks W 0 0 0

end PurifMetrology


