-- Prove2me | Definitions.hex_37.hex_22.Def_PurifMetrology_qfim
-- name    : PurifMetrology_qfim
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:17.056418+00:00
-- url     : https://prove2.me/theorems/3722e8bd-5316-54f1-a7b9-4a105be31513
-- title:
--   Eq. (F2) — the SLD quantum Fisher information matrix $J(\rho_\theta)$ of a possibly rank-deficient family
-- statement:
--   For a family of n×n density matrices ρ on a parameter space ℝ^ι, the partial derivative ∂_i ρ(x) is taken entrywise, and the quantum Fisher information matrix (SLD QFIM) at x is Eq. (F2):
--
--   J(ρ_x)_ij = 2 Σ_{k,k′ : λ_k + λ_{k′} > 0} Re[⟨k|∂_iρ|k′⟩⟨k′|∂_jρ|k⟩] / (λ_k + λ_{k′}),
--
--   where ρ_x = Σ_k λ_k |k⟩⟨k| is a spectral decomposition (an orthonormal eigenbasis). Only pairs with λ_k + λ_{k′} > 0 contribute, so rank-deficient states are allowed; for a pure family ψ = |ψ⟩⟨ψ| the formula is (C19), J(ψ)_ij = 4 Re[⟨∂_iψ|∂_jψ⟩ − ⟨∂_iψ|ψ⟩⟨ψ|∂_jψ⟩].
--
--   **Formalization Note** The eigenbasis is Mathlib's eigenvectorBasis of the Hermitian matrix ρ x; (F2) does not depend on the choice. If ρ x is not Hermitian the value is 0 (never the case for density matrices). The platform's PetzFisher.fisherMatrix is not reused: it requires invertible density matrices.
-- source:
--   arXiv:2605.03975v3, Eq. (F2), SM p. 8 (PDF 16); Eq. (C19), SM p. 5 (PDF 13)

import Mathlib

/-!
# Quantum Fisher information matrix (SLD QFIM)

Sisi Zhou, *Quantum metrology of mixed states via purification*, arXiv:2605.03975v3,
Eq. (F2), SM p. 8 (PDF 16); Eq. (C19), SM p. 5 (PDF 13).

A parameterized family of `n × n` density matrices is a map
`ρ : EuclideanSpace ℝ ι → Matrix n n ℂ` on the parameter space `ℝ^ι`.  Partial derivatives are
taken entrywise: `∂_i A` is the derivative of `t ↦ A(x + t e_i)` at `t = 0` (Mathlib's `lineDeriv`
in the coordinate direction `e_i`); for a differentiable family it is the Fréchet derivative applied
to `e_i`.

The QFIM is defined by Eq. (F2) over an orthonormal eigenbasis `{|k⟩}` of `ρ x`, with the sum
restricted to pairs with `λ_k + λ_{k'} > 0`, so rank-deficient states (in particular pure states,
where (F2) reduces to (C19)) are allowed.  (F2) does not depend on the choice of eigenbasis; Lean
uses Mathlib's `Matrix.IsHermitian.eigenvectorBasis`.
-/

namespace PurifMetrology

open Matrix

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]

/-- The partial derivative `∂ A / ∂ x_i` of a matrix-valued function of `x ∈ ℝ^ι`, entrywise: the
derivative of `t ↦ A(x + t e_i)` at `t = 0`. -/
noncomputable def pderiv (A : EuclideanSpace ℝ ι → Matrix n n ℂ) (x : EuclideanSpace ℝ ι)
    (i : ι) : Matrix n n ℂ :=
  Matrix.of fun a b => lineDeriv ℝ (fun y => A y a b) x (EuclideanSpace.single i 1)

/-- The SLD quantum Fisher information matrix of the family `ρ` at `x`, Eq. (F2):
`J_ij = 2 Σ_{k,k′ : λ_k + λ_{k′} > 0} Re[⟨k|∂_iρ|k′⟩⟨k′|∂_jρ|k⟩] / (λ_k + λ_{k′})`,
where `ρ x = Σ_k λ_k |k⟩⟨k|` is a spectral decomposition.  (Value `0` if `ρ x` is not Hermitian,
which never happens for a family of density matrices.) -/
noncomputable def qfim (ρ : EuclideanSpace ℝ ι → Matrix n n ℂ) (x : EuclideanSpace ℝ ι) :
    Matrix ι ι ℝ :=
  if h : (ρ x).IsHermitian then
    Matrix.of fun i j => 2 * ∑ k : n, ∑ k' : n,
      if 0 < h.eigenvalues k + h.eigenvalues k' then
        ((star (WithLp.ofLp (h.eigenvectorBasis k)) ⬝ᵥ
              (pderiv ρ x i *ᵥ WithLp.ofLp (h.eigenvectorBasis k'))) *
          (star (WithLp.ofLp (h.eigenvectorBasis k')) ⬝ᵥ
              (pderiv ρ x j *ᵥ WithLp.ofLp (h.eigenvectorBasis k)))).re /
          (h.eigenvalues k + h.eigenvalues k')
      else 0
  else 0

end PurifMetrology


