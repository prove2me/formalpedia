-- Prove2me | Definitions.hex_54.hex_9b.Def_Liu2026_Defs
-- name    : Liu2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T20:27:46.921699+00:00
-- url     : https://prove2.me/theorems/549b664f-b3a3-5769-b80a-b208e07793b6
-- title:
--   Frames, real scalar compressions, rank-k projections, operator systems, anticliques, T_down(n,k), the diagonal algebra, Pauli and quaternion matrices, the four-level channel
-- statement:
--   Matrices are complex and indexed by Fin n. IsFrame Q: Q is n x 2 with Q^H Q = I. ScalarOn Q A: Q^H A Q = c I for a real c. IsRankProj k P: P is Hermitian, idempotent, of rank k. PScalar P A: P A P = c P for a real c. IsOpSys V: V is a complex subspace of M_n containing I and closed under conjugate transpose. IsAnticlique k V P: P is a rank-k projection with P X P in C P for every X in V. Tdown n k: the least complex dimension of an operator system in M_n with no (k+1)-anticlique (Weaver). diagAlg n: the diagonal matrices. F a: the matrix unit e_a e_a^H. tl M = M - (tr M / 2) I. nsq X = Re tr(X^H X), ip X Y = Re tr(X^H Y). loss A Q = sum_j nsq(tl(Q^H A_j Q)). Pauli matrices sigma1, sigma2, sigma3; U4 = (I, i sigma1, i sigma2, i sigma3). Hq: the matrices [[alpha, beta], [-conj beta, conj alpha]]. vrec a b = <b|v_a> for v1 = |0>, v2 = |1>, v3 = (|0>+|1>)/sqrt 2, v4 = (|0>+i|1>)/sqrt 2, and Ekr b = diag_a <b|v_a>.
-- source:
--   B. Liu, Rank-two scalar compressions and the dimension threshold for a correctable qubit, arXiv:2612.14414 (2026), Sections 1 to 3

import Mathlib

/-!
# Definitions for B. Liu, "Rank-two scalar compressions and the dimension threshold for a
correctable qubit" (arXiv:2612.14414)

Matrices are complex, indexed by `Fin n`. A *two-frame* is an `n × 2` matrix `Q` with
`Qᴴ Q = I`; its columns are the two logical basis states of a qubit code. A Hermitian
matrix `A` has a *scalar compression* on `Q` when `Qᴴ A Q = λ I` for a real `λ`.
-/

set_option autoImplicit false

namespace Liu2026

open Matrix

/-- An orthonormal two-frame in `ℂⁿ`: `Qᴴ Q = I₂`. -/
def IsFrame {n : ℕ} (Q : Matrix (Fin n) (Fin 2) ℂ) : Prop := Qᴴ * Q = 1

/-- The compression `Qᴴ A Q` of `A` to the code is the scalar `λ I₂` with `λ` real. -/
def ScalarOn {n : ℕ} (Q : Matrix (Fin n) (Fin 2) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ c : ℝ, Qᴴ * A * Q = (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- A rank-`k` orthogonal projection: Hermitian, idempotent, of rank `k`. -/
def IsRankProj {n : ℕ} (k : ℕ) (P : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  P.IsHermitian ∧ P * P = P ∧ P.rank = k

/-- `P A P = λ P` for a real number `λ`. -/
def PScalar {n : ℕ} (P A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ c : ℝ, P * A * P = (c : ℂ) • P

/-- An operator system: a complex subspace of `Mₙ` containing `I` and closed under `ᴴ`. -/
def IsOpSys {n : ℕ} (V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) : Prop :=
  (1 : Matrix (Fin n) (Fin n) ℂ) ∈ V ∧ ∀ X ∈ V, Xᴴ ∈ V

/-- A quantum `k`-anticlique of `V`: a rank-`k` projection `P` with `P V P ⊆ ℂ P`. -/
def IsAnticlique {n : ℕ} (k : ℕ) (V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ))
    (P : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  IsRankProj k P ∧ ∀ X ∈ V, ∃ c : ℂ, P * X * P = c • P

/-- Weaver's lower quantum Turán number `T↓(n,k)`: the least complex dimension of an
operator system in `Mₙ` with no `(k+1)`-anticlique. -/
noncomputable def Tdown (n k : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ V : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ),
    IsOpSys V ∧ Module.finrank ℂ V = d ∧ ∀ P, ¬ IsAnticlique (k + 1) V P}

/-- The diagonal algebra `Dₙ ⊆ Mₙ`. -/
def diagAlg (n : ℕ) : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {X | ∀ a b, a ≠ b → X a b = 0}
  add_mem' := by
    intro X Y hX hY a b hab
    simp [hX a b hab, hY a b hab]
  zero_mem' := by intro a b _; rfl
  smul_mem' := by
    intro c X hX a b hab
    simp [hX a b hab]

/-- `F a = e_a e_aᴴ`, the projection onto the `a`-th basis state. -/
def F {n : ℕ} (a : Fin n) : Matrix (Fin n) (Fin n) ℂ := Matrix.single a a 1

/-- Traceless part `tl M = M - (tr M / 2) I` of a `2 × 2` matrix. -/
noncomputable def tl (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  M - (M.trace / 2) • 1

/-- Squared Frobenius norm `‖X‖² = Re tr(Xᴴ X)`. -/
noncomputable def nsq {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℂ) : ℝ :=
  (Xᴴ * X).trace.re

/-- Real Frobenius inner product `⟨X, Y⟩ = Re tr(Xᴴ Y)`. -/
noncomputable def ip {p q : ℕ} (X Y : Matrix (Fin p) (Fin q) ℂ) : ℝ :=
  (Xᴴ * Y).trace.re

/-- The loss `f(Q) = Σⱼ ‖tl(Qᴴ Aⱼ Q)‖²`. -/
noncomputable def loss {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (Q : Matrix (Fin n) (Fin 2) ℂ) : ℝ :=
  ∑ j, nsq (tl (Qᴴ * A j * Q))

/-- Pauli matrices. -/
def σ1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def σ2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def σ3 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The four unitaries `𝒰 = {I, iσ₁, iσ₂, iσ₃}`, indexed by `Fin 4`. -/
def U4 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, Complex.I • σ1, Complex.I • σ2, Complex.I • σ3]

/-- The quaternion matrices `ℍ = {[[α, β], [-β̄, ᾱ]]}` inside `M₂(ℂ)`. -/
def Hq : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
  {h | ∃ α β : ℂ, h = !![α, β; -(starRingEnd ℂ) β, (starRingEnd ℂ) α]}

/-- The environment records `v₁ = |0⟩, v₂ = |1⟩, v₃ = (|0⟩+|1⟩)/√2, v₄ = (|0⟩+i|1⟩)/√2`,
as `v a b = ⟨b | v_a⟩`. -/
noncomputable def vrec : Fin 4 → Fin 2 → ℂ :=
  ![![1, 0], ![0, 1],
    ![1 / (Real.sqrt 2 : ℂ), 1 / (Real.sqrt 2 : ℂ)],
    ![1 / (Real.sqrt 2 : ℂ), Complex.I / (Real.sqrt 2 : ℂ)]]

/-- The two diagonal Kraus operators of the four-level example: `(E b)ₐₐ = ⟨b | v_a⟩`. -/
noncomputable def Ekr (b : Fin 2) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal (fun a => vrec a b)

end Liu2026


