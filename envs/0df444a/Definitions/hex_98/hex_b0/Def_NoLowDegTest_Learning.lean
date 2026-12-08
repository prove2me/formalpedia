-- Prove2me | Definitions.hex_98.hex_b0.Def_NoLowDegTest_Learning
-- name    : NoLowDegTest_Learning
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:44:10.829347+00:00
-- url     : https://prove2.me/theorems/98b01fad-114f-55f9-9138-0acc946ae5bf
-- title:
--   POVMs, success probabilities, the pretty-good measurement, $H_{1/2}$, the Bhattacharyya coefficient and the law of $c^\perp+e_t$
-- statement:
--   - A **POVM** with outcomes in a finite set $S$: positive semidefinite $\{M_s\}_{s\in S}$ with $\sum_sM_s=I$; $\Pr[M\text{ outputs }s\mid|\phi\rangle]=\langle\phi|M_s|\phi\rangle$.
--   - **Pretty-good measurement** of the vectors $|\phi'_s\rangle=\sqrt{p_s}|\phi_s\rangle$: $\rho=\sum_s|\phi'_s\rangle\langle\phi'_s|$ and $M_s=\rho^{-1/2}|\phi'_s\rangle\langle\phi'_s|\rho^{-1/2}$, with $\rho^{-1/2}$ the inverse square root on the support of $\rho$. These sum to the support projector $\Pi$; the remainder $I-\Pi$ is added to one fixed outcome $s_0$ to obtain a POVM.
--   - $\sqrt\rho$ for positive semidefinite $\rho$ (functional calculus).
--   - $H_{1/2}(p)=2\log_q\sum_i\sqrt{p_i}$; $\mathrm{BC}(P,Q)=\sum_x\sqrt{P(x)Q(x)}$.
--   - $G\in\mathbb F_q^{k\times n}$ is a generator matrix of $C$ in Section 4's sense when its rows form a basis of $C$ ($k=\dim C$).
--   - The law of $X=c^\perp+e_t$ ($c^\perp$ uniform on $C^\perp$, independent of $e_t$): $\Pr[X=x]=|C^\perp|^{-1}\sum_{u\in C^\perp}\Pr[e_t=x-u]$. $U_n$ is the uniform law on $\mathbb F_q^n$.
--
--   **Formalization Note** The completion by $I-\Pi$ changes no success probability on vectors in the support of $\rho$; all statements apply it to such vectors.
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Section 4, pp. 21-24; Appendix A, pp. 33-35

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic

set_option autoImplicit false

open Matrix ComplexOrder

/-!
POVMs, the pretty-good measurement, geometrically uniform ensembles, the Rényi-1/2 entropy and the
Bhattacharyya coefficient of Alrabiah, Arunachalam, Grewal and Wright, *No low-degree tests for
quantum states* (arXiv:2608.00265v1), Section 4 (pp. 21-24) and Appendix A (pp. 33-35).
-/

namespace NoLowDegTest

/-- A POVM on `ℂ^κ` with outcomes in the finite set `S` (p. 21): positive semidefinite matrices
summing to the identity. -/
def IsPOVM {S κ : Type*} [Fintype S] [Fintype κ] [DecidableEq κ] (M : S → Matrix κ κ ℂ) : Prop :=
  (∀ s, (M s).PosSemidef) ∧ ∑ s, M s = 1

/-- `Pr[M outputs s | |ϕ⟩] = ⟨ϕ|M_s|ϕ⟩` (p. 21), as a real number. -/
noncomputable def succProb {S κ : Type*} [Fintype κ] (M : S → Matrix κ κ ℂ) (s : S) (ϕ : κ → ℂ) :
    ℝ :=
  (star ϕ ⬝ᵥ (M s *ᵥ ϕ)).re

/-- The inverse square root `ρ^{−1/2}` of a positive semidefinite `ρ`, taken over its non-zero
eigenvalues (p. 22): `f(ρ)` for `f(λ) = λ^{−1/2}` if `λ > 0`, `f(0) = 0` (continuous functional
calculus of the Hermitian matrix `ρ`). -/
noncomputable def invSqrt {κ : Type*} [Fintype κ] [DecidableEq κ] (ρ : Matrix κ κ ℂ) :
    Matrix κ κ ℂ :=
  cfc (fun x : ℝ => if 0 < x then (Real.sqrt x)⁻¹ else 0) ρ

/-- The square root `√ρ` of a positive semidefinite matrix (continuous functional calculus). -/
noncomputable def sqrtM {κ : Type*} [Fintype κ] [DecidableEq κ] (ρ : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  cfc Real.sqrt ρ

/-- The pretty-good measurement of the ensemble of unnormalized vectors `ϕ′_s = √p_s |ϕ_s⟩`
(p. 22): `M_s = ρ^{−1/2}|ϕ′_s⟩⟨ϕ′_s|ρ^{−1/2}` with `ρ = ∑_s |ϕ′_s⟩⟨ϕ′_s|`. These operators sum to
the projector `Π` onto the support of `ρ`; to obtain a POVM the remainder `I − Π` is added to the
fixed outcome `s₀` (it annihilates every `ϕ′_s`, so no success probability changes). -/
noncomputable def pgm {S κ : Type*} [Fintype S] [DecidableEq S] [Fintype κ] [DecidableEq κ]
    (ϕ' : S → κ → ℂ) (s₀ : S) : S → Matrix κ κ ℂ :=
  let ρ := ∑ s, proj (ϕ' s)
  let M := fun s => invSqrt ρ * proj (ϕ' s) * invSqrt ρ
  fun s => M s + if s = s₀ then 1 - ∑ s', M s' else 0

/-- The Rényi entropy of order 1/2, `H_{1/2}(p) = 2 log_q (∑_i √p_i)` (p. 22). -/
noncomputable def renyiHalf {S : Type*} [Fintype S] (q : ℕ) (p : S → ℝ) : ℝ :=
  2 * Real.logb q (∑ s, Real.sqrt (p s))

/-- The Bhattacharyya coefficient `BC(P, Q) = ∑_x √(P(x) Q(x))` (p. 22). -/
noncomputable def bhatt {X : Type*} [Fintype X] (P Q : X → ℝ) : ℝ :=
  ∑ x, Real.sqrt (P x * Q x)

/-- `G` is a generator matrix of `C` in the sense of Section 4 (p. 22): its rows form a basis of
`C`, so `G ∈ F_q^{k×n}` with `k = dim C`. -/
def IsBasisRows {ι : Type*} {q k : ℕ} (G : Matrix (Fin k) ι (ZMod q))
    (C : Submodule (ZMod q) (ι → ZMod q)) : Prop :=
  LinearIndependent (ZMod q) (fun i => G i) ∧ Submodule.span (ZMod q) (Set.range G) = C

open Classical in
/-- The law of `X = c^⊥ + e_t` for `c^⊥` uniform on `C^⊥` and `e_t ∼ E^t_{n,q}` independent
(Theorem 4.3, p. 22): `Pr[X = x] = |C^⊥|^{−1} ∑_{u ∈ C^⊥} Pr[e_t = x − u]`. -/
noncomputable def dualPlusErrLaw {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q]
    (C : Submodule (ZMod q) (ι → ZMod q)) (t : ℕ) (x : ι → ZMod q) : ℝ :=
  (Nat.card (dualCode C) : ℝ)⁻¹ * ∑ u : dualCode C, errorProb q t (x - (u : ι → ZMod q))

/-- The uniform distribution `U_n` on `F_q^ι` (p. 8). -/
noncomputable def uniformLaw {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [NeZero q] (_x : ι → ZMod q) : ℝ :=
  (Fintype.card (ι → ZMod q) : ℝ)⁻¹

end NoLowDegTest


