-- Prove2me | Definitions.hex_32.hex_60.Def_PurifMetrology_paramC
-- name    : PurifMetrology_paramC
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:28:29.12781+00:00
-- url     : https://prove2.me/theorems/3260eb97-5b48-5b52-a8f9-94564a09dd52
-- title:
--   Eqs. (C1)–(C2) — the Appendix C parameterizations, $\mathrm{PU}(r)$ and $d_{\mathrm{PU}}$
-- statement:
--   ‖A‖ = ‖A‖_∞ is the operator norm. PU(r) = U(r)/U(1) is represented by unitary r×r matrices together with d_PU(U, U0) = min_α ‖U − U0 e^{iα}‖ (an infimum over α ∈ ℝ, attained) and equality in PU(r) (and equality of rays in CP^{dr−1}) is equality up to a phase e^{iα} (PhaseEq).
--
--   For a fixed basis {H_i}_{i=1}^{r²−1} of the traceless Hermitian r×r matrices (IsTracelessHermitianBasis: Hermitian, traceless, ℝ-linearly independent), expChart H φ = exp(−i Σ_i φ_i H_i).
--
--   (C2) |ψ_θ,U⟩ = Σ_{j≤r} √λ_j,θ |e_j,θ⟩_S ⊗ U|j⟩_E, with |j⟩ the standard basis of ℂ^r.
--   (C1) |ψ_θ,φ⟩ = Σ_{j≤r} √λ_j,θ |e_j,θ⟩_S ⊗ exp(−i Σ φ_i H_i) Ǔ|j⟩_E, which depends on Ǔ; the pure family ϕ = (θ, φ) ↦ |ψ_θ,φ⟩⟨ψ_θ,φ| on ℝ^{m+r²−1}; φ̌ = 0.
--
--   The infidelity of two state vectors is 1 − |⟨u|v⟩|².
-- source:
--   arXiv:2605.03975v3, End Matter p. 7; Appendix C, Eqs. (C1)–(C2), SM pp. 2–3 (PDF 10–11)

import Mathlib
import Definitions.hex_b5.hex_4a.Def_PurifMetrology_purification

/-!
# The Appendix C parameterizations, `PU(r)` and `d_PU`

Sisi Zhou, *Quantum metrology of mixed states via purification*, arXiv:2605.03975v3,
End Matter p. 7 (PDF 7) and Appendix C, Eqs. (C1)–(C2), SM pp. 2–3 (PDF 10–11).

* `opNorm A = ‖A‖ = ‖A‖_∞`, the operator (Schatten-∞) norm (End Matter: `‖·‖ = ‖·‖_∞`).
* `PU(r) = U(r)/U(1)` is encoded by unitary matrices together with
  `dPU U U₀ = inf_α ‖U − U₀ e^{iα}‖` (the paper's `min_α`; the infimum over the circle is attained)
  and equality in `PU(r)` (and of rays in `CP^{dr−1}`) as `PhaseEq`: equality up to a phase `e^{iα}`.
* `expChart H φ = exp(−i Σ_i φ_i H_i)` for a fixed basis `{H_i}` of traceless Hermitian `r × r`
  matrices (`IsTracelessHermitianBasis`).
* (C2) `|ψ_{θ,U}⟩ = Σ_{j ≤ r} √λ_{j,θ} |e_{j,θ}⟩ ⊗ U|j⟩` (`purU`), `|j⟩` the standard basis of `ℂ^r`.
* (C1) `|ψ_{θ,φ}⟩ = Σ_{j ≤ r} √λ_{j,θ} |e_{j,θ}⟩ ⊗ exp(−i Σ φ_i H_i) Ǔ |j⟩` (`purC`), which depends on
  `Ǔ`; `purCFamily` is the pure-state family `ϕ = (θ, φ) ↦ |ψ_{θ,φ}⟩⟨ψ_{θ,φ}|`, with `φ̌ = 0`.
* `infidelity u v = 1 − |⟨u|v⟩|²`.
-/

namespace PurifMetrology

open Matrix

variable {m d r : ℕ}

/-- The operator norm `‖A‖ = ‖A‖_∞` of a square complex matrix acting on `ℂ^n` (Euclidean norm). -/
noncomputable def opNorm {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖

/-- `d_PU(U, U₀) = min_α ‖U − U₀ e^{iα}‖`, the metric of `PU(r) = U(r)/U(1)` (SM p. 3). -/
noncomputable def dPU {n : Type*} [Fintype n] [DecidableEq n] (U U₀ : Matrix n n ℂ) : ℝ :=
  ⨅ α : ℝ, opNorm (U - Complex.exp ((α : ℂ) * Complex.I) • U₀)

/-- Equality up to a global phase: equality in `PU(r)` for unitaries, equality of rays in
`CP^{dr−1}` for state vectors. -/
def PhaseEq {V : Type*} [SMul ℂ V] (a b : V) : Prop :=
  ∃ α : ℝ, a = Complex.exp ((α : ℂ) * Complex.I) • b

/-- `{H_i}_{i=1}^{r²−1}` is a (fixed) basis of the traceless Hermitian `r × r` matrices. -/
def IsTracelessHermitianBasis (H : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ) : Prop :=
  (∀ i, (H i).IsHermitian) ∧ (∀ i, (H i).trace = 0) ∧ LinearIndependent ℝ H

/-- `exp(−i Σ_i φ_i H_i)`. -/
noncomputable def expChart (H : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ)
    (φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))) : Matrix (Fin r) (Fin r) ℂ :=
  NormedSpace.exp (-Complex.I • ∑ i, (φ i : ℂ) • H i)

/-- (C2) `|ψ_{θ,U}⟩ = Σ_{j<r} √λ_{j,θ} |e_{j,θ}⟩_S ⊗ U|j⟩_E`. -/
noncomputable def purU (hrd : r ≤ d) (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ)) (θ : EuclideanSpace ℝ (Fin m))
    (U : Matrix (Fin r) (Fin r) ℂ) : Fin d × Fin r → ℂ :=
  fun p => ∑ j : Fin r,
    (Real.sqrt (lam (Fin.castLE hrd j) θ) : ℂ) * e (Fin.castLE hrd j) θ p.1 * U p.2 j

/-- (C1) `|ψ_{θ,φ}⟩ = Σ_{j<r} √λ_{j,θ} |e_{j,θ}⟩_S ⊗ exp(−i Σ φ_i H_i) Ǔ |j⟩_E`. -/
noncomputable def purC (hrd : r ≤ d) (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (H : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ) (Uc : Matrix (Fin r) (Fin r) ℂ)
    (θ : EuclideanSpace ℝ (Fin m)) (φ : EuclideanSpace ℝ (Fin (r ^ 2 - 1))) :
    Fin d × Fin r → ℂ :=
  purU hrd lam e θ (expChart H φ * Uc)

/-- The pure-state family `ϕ = (θ, φ) ↦ |ψ_{θ,φ}⟩⟨ψ_{θ,φ}|` of (C1) on `ℝ^{m + r² − 1}`. -/
noncomputable def purCFamily (hrd : r ≤ d) (lam : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (e : Fin d → EuclideanSpace ℝ (Fin m) → (Fin d → ℂ))
    (H : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ) (Uc : Matrix (Fin r) (Fin r) ℂ) :
    EuclideanSpace ℝ (Fin m ⊕ Fin (r ^ 2 - 1)) → Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ :=
  fun ϕ => proj (purC hrd lam e H Uc (thetaPart ϕ) (phiPart ϕ))

/-- The infidelity `1 − |⟨u|v⟩|²` of two state vectors. -/
noncomputable def infidelity {n : Type*} [Fintype n] (u v : n → ℂ) : ℝ :=
  1 - ‖star u ⬝ᵥ v‖ ^ 2

end PurifMetrology


