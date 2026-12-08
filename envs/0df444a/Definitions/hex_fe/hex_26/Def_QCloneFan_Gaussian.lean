-- Prove2me | Definitions.hex_fe.hex_26.Def_QCloneFan_Gaussian
-- name    : QCloneFan_Gaussian
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:02:30.233519+00:00
-- url     : https://prove2.me/theorems/fe263e36-0253-5146-8276-d0783fe6804b
-- title:
--   Fock space, coherent states, the Gaussian single-clone mixture (298), symmetric Gaussian cloners, quadrature transformations and requirements (308)-(311)
-- statement:
--   # Gaussian cloning of coherent states (Sec. VIII, pp. 67-70)
--
--   arXiv:1301.2956v4, Sec. VIII. One bosonic mode per system, `ħ = 1`, `a = (x + ip)/√2`,
--   vacuum variance `1/2`, coherent states `|α⟩`, `α = (x + ip)/√2` (Eq. (297)).
--
--   **Schrödinger picture (Sec. VIII.A).**
--   * `Fock ι = ℓ²(ι)` — the Fock space of several modes in the photon-number basis
--     (`ι = Fin N → ℕ` for `N` modes).
--   * `cohCoeff α n = e^{−|α|²/2} αⁿ/√(n!)` — the Fock amplitudes of `|α⟩`; `|α⟩^{⊗N}` has amplitudes
--     `∏ᵢ cohCoeff α (xᵢ)`.
--   * A linear completely positive trace-preserving map `C_{N,M}` from `N` modes to `M` modes is
--     represented by a Stinespring isometry `V : ℓ²(ℕ^N) → ℓ²(ℕ × ℕ^M)` (the environment has the
--     countable basis `ℕ`; every such channel on separable spaces has this form), and
--     `C(|ψ⟩⟨ψ|) = Tr_env V|ψ⟩⟨ψ|V†`.
--   * `cloneReduce u k n n'` — the Fock matrix element `⟨n|ρ_k|n'⟩` of the reduced state of output
--     mode `k` of the output vector `u` (environment and the other `M − 1` modes traced out).
--   * `gaussMix s α` — the Fock matrix of the Gaussian mixture (298),
--     `(1/(πs)) ∫ d²β e^{−|β|²/s} D(β)|α⟩⟨α|D(β)†` with `s = σ²_{N,M} > 0` (`d²β = d(Re β) d(Im β)`),
--     using `D(β)|α⟩⟨α|D(β)† = |α+β⟩⟨α+β|`; for `s = 0` it is `|α⟩⟨α|` (the limit, perfect cloning).
--   * `IsSymGaussCloner N M s V` — `V` is an `N → M` symmetric Gaussian cloner with added noise `s`:
--     every single clone of `|α⟩^{⊗N}` is the mixture (298) with the same `s`, for every `α`.
--   * `cloneFid u k α = ⟨α|ρ_k|α⟩`, `mixFid s α = ⟨α|ρ₁|α⟩` for `ρ₁` of (298).
--
--   **Heisenberg picture (Secs. VIII.B-D).** A linear canonical transformation of the quadratures of
--   the modes `ι` is a real matrix `S` on `ι × Fin 2` (`(k, 0)` is `x_k`, `(k, 1)` is `p_k`):
--   `Q″ = S Q`.
--   * `PreservesCCR S` — requirement 3 (311): `S Ω Sᵀ = Ω` (`[x_j, p_k] = iδ_{jk}`, all other
--     commutators zero).
--   * `ladderToQuad u v` — the quadrature matrix of `a′_k = Σ_l (u_{kl} a_l + v_{kl} a_l†)`.
--   * For an input of coherent states and vacua (every mode with symmetrized covariance `I/2`), the
--     output means are `S μ` and the variance of `v = c x″_k + d p″_k` is
--     `quadVariance S k c d = ½ Σ_q (c S_{(k,0),q} + d S_{(k,1),q})²` (Eqs. (308)-(310)).
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. VIII, Eqs. (297)-(311), pp. 67-69

import Mathlib
import Definitions.hex_2e.hex_0e.Def_QCloneFan_Basic

/-!
# Gaussian cloning of coherent states (Sec. VIII, pp. 67-70)

arXiv:1301.2956v4, Sec. VIII. One bosonic mode per system, `ħ = 1`, `a = (x + ip)/√2`,
vacuum variance `1/2`, coherent states `|α⟩`, `α = (x + ip)/√2` (Eq. (297)).

**Schrödinger picture (Sec. VIII.A).**
* `Fock ι = ℓ²(ι)` — the Fock space of several modes in the photon-number basis
  (`ι = Fin N → ℕ` for `N` modes).
* `cohCoeff α n = e^{−|α|²/2} αⁿ/√(n!)` — the Fock amplitudes of `|α⟩`; `|α⟩^{⊗N}` has amplitudes
  `∏ᵢ cohCoeff α (xᵢ)`.
* A linear completely positive trace-preserving map `C_{N,M}` from `N` modes to `M` modes is
  represented by a Stinespring isometry `V : ℓ²(ℕ^N) → ℓ²(ℕ × ℕ^M)` (the environment has the
  countable basis `ℕ`; every such channel on separable spaces has this form), and
  `C(|ψ⟩⟨ψ|) = Tr_env V|ψ⟩⟨ψ|V†`.
* `cloneReduce u k n n'` — the Fock matrix element `⟨n|ρ_k|n'⟩` of the reduced state of output
  mode `k` of the output vector `u` (environment and the other `M − 1` modes traced out).
* `gaussMix s α` — the Fock matrix of the Gaussian mixture (298),
  `(1/(πs)) ∫ d²β e^{−|β|²/s} D(β)|α⟩⟨α|D(β)†` with `s = σ²_{N,M} > 0` (`d²β = d(Re β) d(Im β)`),
  using `D(β)|α⟩⟨α|D(β)† = |α+β⟩⟨α+β|`; for `s = 0` it is `|α⟩⟨α|` (the limit, perfect cloning).
* `IsSymGaussCloner N M s V` — `V` is an `N → M` symmetric Gaussian cloner with added noise `s`:
  every single clone of `|α⟩^{⊗N}` is the mixture (298) with the same `s`, for every `α`.
* `cloneFid u k α = ⟨α|ρ_k|α⟩`, `mixFid s α = ⟨α|ρ₁|α⟩` for `ρ₁` of (298).

**Heisenberg picture (Secs. VIII.B-D).** A linear canonical transformation of the quadratures of
the modes `ι` is a real matrix `S` on `ι × Fin 2` (`(k, 0)` is `x_k`, `(k, 1)` is `p_k`):
`Q″ = S Q`.
* `PreservesCCR S` — requirement 3 (311): `S Ω Sᵀ = Ω` (`[x_j, p_k] = iδ_{jk}`, all other
  commutators zero).
* `ladderToQuad u v` — the quadrature matrix of `a′_k = Σ_l (u_{kl} a_l + v_{kl} a_l†)`.
* For an input of coherent states and vacua (every mode with symmetrized covariance `I/2`), the
  output means are `S μ` and the variance of `v = c x″_k + d p″_k` is
  `quadVariance S k c d = ½ Σ_q (c S_{(k,0),q} + d S_{(k,1),q})²` (Eqs. (308)-(310)).
-/

noncomputable section

namespace QCloneFan

open MeasureTheory
open scoped ComplexConjugate

/-- The Fock space `ℓ²(ι)` (photon-number basis indexed by `ι`). -/
abbrev Fock (ι : Type*) := lp (fun _ : ι => ℂ) 2

/-- The Fock amplitudes of the coherent state `|α⟩`: `⟨n|α⟩ = e^{−|α|²/2} αⁿ/√(n!)`. -/
def cohCoeff (α : ℂ) (n : ℕ) : ℂ :=
  Complex.exp (-(‖α‖ ^ 2 : ℝ) / 2) * α ^ n / (Real.sqrt (n.factorial) : ℂ)

/-- `⟨n|ρ_k|n′⟩` for output mode `k` of the output vector `u ∈ ℓ²(ℕ × ℕ^M)` (environment first):
`Σ_{e, m : m_k = n} u(e, m) u(e, m[k ↦ n′])*`. -/
def cloneReduce {M : ℕ} (u : Fock (ℕ × (Fin M → ℕ))) (k : Fin M) (n n' : ℕ) : ℂ :=
  ∑' p : ℕ × (Fin M → ℕ),
    if p.2 k = n then u p * conj (u (p.1, Function.update p.2 k n')) else 0

/-- The Fock matrix of the single-clone state (298):
`(1/(πs)) ∫ d²β e^{−|β|²/s} ⟨n|α+β⟩⟨α+β|n′⟩` for `s > 0`; `⟨n|α⟩⟨α|n′⟩` for `s = 0`. -/
def gaussMix (s : ℝ) (α : ℂ) (n n' : ℕ) : ℂ :=
  if s = 0 then cohCoeff α n * conj (cohCoeff α n')
  else ((1 / (Real.pi * s) : ℝ) : ℂ) *
    ∫ β : ℂ, (Real.exp (-(‖β‖ ^ 2) / s) : ℂ) * (cohCoeff (α + β) n * conj (cohCoeff (α + β) n'))

/-- Sec. VIII.A, Eq. (298): `V` (the Stinespring isometry of a linear CPTP map `C_{N,M}`) is an
`N → M` symmetric Gaussian cloner with noise `s = σ²_{N,M}`: for every `α`, every single clone of
`C(|α⟩⟨α|^{⊗N})` is the mixture (298) with variance `s`. -/
def IsSymGaussCloner (N M : ℕ) (s : ℝ)
    (V : Fock (Fin N → ℕ) →ₗᵢ[ℂ] Fock (ℕ × (Fin M → ℕ))) : Prop :=
  ∀ (α : ℂ) (ψ : Fock (Fin N → ℕ)), (∀ x, ψ x = ∏ i, cohCoeff α (x i)) →
    ∀ (k : Fin M) (n n' : ℕ), cloneReduce (V ψ) k n n' = gaussMix s α n n'

/-- The cloning fidelity `⟨α|ρ_k|α⟩` of output mode `k` of `u`. -/
def cloneFid {M : ℕ} (u : Fock (ℕ × (Fin M → ℕ))) (k : Fin M) (α : ℂ) : ℂ :=
  ∑' n, ∑' n', conj (cohCoeff α n) * cloneReduce u k n n' * cohCoeff α n'

/-- `⟨α|ρ₁|α⟩` for the single-clone state (298). -/
def mixFid (s : ℝ) (α : ℂ) : ℂ :=
  ∑' n, ∑' n', conj (cohCoeff α n) * gaussMix s α n n' * cohCoeff α n'

section Quadratures

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The symplectic form `Ω`: `Ω_{(j,x),(k,p)} = δ_{jk}`, `Ω_{(j,p),(k,x)} = −δ_{jk}`, else `0`
(`[Q_a, Q_b] = i Ω_{ab}`). -/
def sympForm (ι : Type*) [DecidableEq ι] : Matrix (ι × Fin 2) (ι × Fin 2) ℝ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then (if p.2 = 0 ∧ q.2 = 1 then 1 else if p.2 = 1 ∧ q.2 = 0 then -1 else 0)
    else 0

/-- Requirement 3 (311): the linear transformation `Q″ = S Q` preserves the canonical commutation
relations, `S Ω Sᵀ = Ω`. -/
def PreservesCCR (S : Matrix (ι × Fin 2) (ι × Fin 2) ℝ) : Prop :=
  S * sympForm ι * S.transpose = sympForm ι

/-- The quadrature matrix of `a′_k = Σ_l (u_{kl} a_l + v_{kl} a_l†)` with `a = (x + ip)/√2`:
`x′ = Σ Re(u+v) x − Im(u−v) p`, `p′ = Σ Im(u+v) x + Re(u−v) p`. -/
def ladderToQuad (u v : Matrix ι ι ℂ) : Matrix (ι × Fin 2) (ι × Fin 2) ℝ :=
  Matrix.of fun p q =>
    if p.2 = 0 then
      (if q.2 = 0 then (u p.1 q.1 + v p.1 q.1).re else -(u p.1 q.1 - v p.1 q.1).im)
    else
      (if q.2 = 0 then (u p.1 q.1 + v p.1 q.1).im else (u p.1 q.1 - v p.1 q.1).re)

/-- The variance of `v″ = c x″_k + d p″_k` when every input mode is a coherent state or the vacuum
(symmetrized covariance `I/2`): `½ Σ_q (c S_{(k,0),q} + d S_{(k,1),q})²`. -/
def quadVariance (S : Matrix (ι × Fin 2) (ι × Fin 2) ℝ) (k : ι) (c d : ℝ) : ℝ :=
  (1 / 2) * ∑ q, (c * S (k, 0) q + d * S (k, 1) q) ^ 2

end Quadratures

end QCloneFan


