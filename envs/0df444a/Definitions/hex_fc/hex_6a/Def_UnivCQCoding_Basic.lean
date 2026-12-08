-- Prove2me | Definitions.hex_fc.hex_6a.Def_UnivCQCoding_Basic
-- name    : UnivCQCoding_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:56:13.104545+00:00
-- url     : https://prove2.me/theorems/fc6a9452-125e-52a9-aca7-0e4f50aba15f
-- title:
--   States, cq channels, tensor products, codes and average error, types, unitary invariance, permutations
-- statement:
--   Standing objects of the paper (pp. 2-3, 7, 10-11, 19).
--
--   * A finite-dimensional Hilbert space is $\mathbb C^H$ for a finite index set $H$ (in the theorems $H=\{0,\dots,d-1\}$); $\mathrm D(H)$ is the set of density matrices (positive semidefinite, trace one). A classical-quantum channel is a map $W:\mathcal X\to\mathrm D(H)$, $x\mapsto\rho_x$, used memorylessly: $\rho_{x^n}=\rho_{x_1}\otimes\cdots\otimes\rho_{x_n}$.
--   * The tensor product $A_1\otimes\cdots\otimes A_n$ is the matrix on strings $j\in H^n$ with entries $\prod_i (A_i)_{j_ik_i}$; $A^{\otimes n}$ is the tensor power.
--   * A POVM is a family of positive semidefinite matrices summing to $I$. A length-$n$ code with $M$ messages is a list of codewords $x^n(1),\dots,x^n(M)\in\mathcal X^n$ and a POVM $\{\Lambda_m\}$ on $(\mathbb C^H)^{\otimes n}$; its average error (eq. (1)) is $P_e=1-\frac1M\sum_m\operatorname{Tr}[\Lambda_m\rho_{x^n(m)}]$ (real part).
--   * The normalized error exponent is $-\frac1n\log\varepsilon$ in the extended reals, with $-\log 0=+\infty$; all logarithms are natural (p. 7).
--   * $x^n$ has type $Q$ if every letter $a$ occurs exactly $nQ(a)$ times (A13); $Q$ is an $n$-type if it is a probability vector with $nQ(a)\in\mathbb Z_{\ge0}$; $T^n_Q$ is the type class.
--   * A decoder is unitary invariant (eq. (4)) if $(U^\dagger)^{\otimes n}\Lambda_m U^{\otimes n}=\Lambda_m$ for every unitary $U$ and every $m$.
--   * For a permutation $\pi$ of the $n$ positions, $\pi(x^n)_i=x_{\pi^{-1}(i)}$ and $U_\pi$ permutes the tensor factors, $(U_\pi)_{j,j'}=1$ iff $j'=j\circ\pi$, so that $U_\pi\rho_{x^n}U_\pi^\dagger=\rho_{\pi(x^n)}$.
--   * $\|A\|$ is the operator norm; $A^t$ for a positive (semi)definite $A$ is the real power by functional calculus.
--
--   **Formalization Note** Codewords are a list (a function from message indices), as in the tuple of eq. (1). The error exponent returns $+\infty$ when the error is $0$. Powers use the continuous functional calculus with $\mathrm{Real.rpow}$ ($0^t=0$ for $t\neq0$).
-- source:
--   Watanabe, Hayashi, Matsuura, Cheng, Universality Sacrifices Reliability in Classical-Quantum Channel Coding, arXiv:2610.01941v1, Definitions and eq. (1), p. 2; eq. (4), p. 3; error exponents, p. 7; (A13), p. 10; (C7), p. 19

import Mathlib

open Matrix
open scoped ComplexOrder

namespace UnivCQCoding

/-!
# States, cq channels, tensor products, codes, average error, types, permutations

Watanabe, Hayashi, Matsuura, Cheng, *Universality Sacrifices Reliability in Classical-Quantum
Channel Coding*, arXiv:2610.01941v1, p. 2 (cq channels, codes, eq. (1)), p. 3 (eq. (4)),
p. 7 (error exponents, `−log 0 = +∞`, natural logarithms), pp. 10-11 (types, (A13)), p. 19 and
p. 24 (permutation action, (C7)).

* A finite-dimensional Hilbert space is `ℂ^H` for a finite index type `H` (`H = Fin d`);
  operators are `Matrix H H ℂ`. `D(H)`: positive semidefinite matrices of trace one (`IsDensity`).
* A classical-quantum channel is a map `W : X → Matrix H H ℂ` with every `W x` a density matrix.
* `prodOp A` is the tensor product `A₁ ⊗ ⋯ ⊗ Aₙ` on `(Fin n → H)`, with entries
  `∏ᵢ (Aᵢ)_{jᵢ kᵢ}`; `tensorPow A n = A^{⊗n}`; `prodOp (fun i => W (x i)) = ρ_{xⁿ}`.
* A POVM indexed by `ι` is a family of positive semidefinite matrices summing to the identity.
* A length-`n` code with `M` messages is a list of codewords `word : Fin M → (Fin n → X)` and a
  POVM `dec : Fin M → Matrix (Fin n → H) (Fin n → H) ℂ`; the average error (eq. (1)) is
  `1 − (1/M) ∑ₘ Re Tr[Λₘ ρ_{xⁿ(m)}]`.
* The normalized error exponent `−(1/n) log ε`, with `−log 0 = +∞` (p. 7), lives in `EReal`.
* `HasType x Q`: every letter `a` occurs exactly `n·Q(a)` times in `x` (A13); `typeClass n Q`
  is `T^n_Q`. Constant composition: every codeword has the same type.
* Unitary invariance of a decoder (eq. (4)): `(U^†)^{⊗n} Λₘ U^{⊗n} = Λₘ` for every unitary `U`.
* Permutations: `(π • xⁿ)ᵢ = x_{π⁻¹ i}` (`permString`) and the unitary `U_π` permuting tensor
  factors (`permOp`, `(U_π)_{j,j'} = 1` iff `j' = j ∘ π`); with these,
  `U_π ρ_{xⁿ} U_π^† = ρ_{π • xⁿ}`.
* `opNorm A`: the operator norm (largest singular value) `‖A‖`.
* `mpow A t`: the real power `A^t` of a positive (semi)definite matrix by functional calculus.
-/

/-- `D(H)`: a density matrix, positive semidefinite of unit trace. -/
def IsDensity {H : Type*} [Fintype H] (ρ : Matrix H H ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A POVM: positive semidefinite effects summing to the identity. -/
def IsPOVM {ι H : Type*} [Fintype ι] [Fintype H] [DecidableEq H] (Λ : ι → Matrix H H ℂ) :
    Prop :=
  (∀ i, (Λ i).PosSemidef) ∧ ∑ i, Λ i = 1

/-- The tensor product `A₀ ⊗ A₁ ⊗ ⋯ ⊗ A_{n-1}` on `(ℂ^H)^{⊗n}`, indexed by strings
`Fin n → H`: entry `(j, k)` is `∏ᵢ (Aᵢ)_{jᵢ kᵢ}`. -/
def prodOp {n : ℕ} {H : Type*} (A : Fin n → Matrix H H ℂ) : Matrix (Fin n → H) (Fin n → H) ℂ :=
  fun j k => ∏ i, A i (j i) (k i)

/-- The tensor power `A^{⊗n}`. -/
def tensorPow {H : Type*} (A : Matrix H H ℂ) (n : ℕ) : Matrix (Fin n → H) (Fin n → H) ℂ :=
  prodOp (fun _ : Fin n => A)

/-- The output state `ρ_{xⁿ} = ρ_{x₁} ⊗ ⋯ ⊗ ρ_{xₙ}` of the memoryless channel `W`. -/
def chanOut {X H : Type*} (W : X → Matrix H H ℂ) {n : ℕ} (x : Fin n → X) :
    Matrix (Fin n → H) (Fin n → H) ℂ :=
  prodOp (fun i => W (x i))

/-- Average error probability of a code (eq. (1), p. 2), equally likely messages:
`1 − (1/M) ∑ₘ Re Tr[Λₘ ρ_{xⁿ(m)}]`. -/
noncomputable def errProb {X H : Type*} [Fintype H] (W : X → Matrix H H ℂ) {n M : ℕ}
    (word : Fin M → Fin n → X) (dec : Fin M → Matrix (Fin n → H) (Fin n → H) ℂ) : ℝ :=
  1 - (1 / (M : ℝ)) * ∑ m, ((dec m * chanOut W (word m)).trace).re

/-- The normalized error exponent `−(1/n) log ε` in `EReal`, with `−log 0 = +∞` (p. 7). -/
noncomputable def errExp (n : ℕ) (ε : ℝ) : EReal :=
  if ε ≤ 0 then ⊤ else ((-Real.log ε / (n : ℝ) : ℝ) : EReal)

/-- `xⁿ` has type `Q` (A13): every letter `a` occurs exactly `n·Q(a)` times. -/
def HasType {X : Type*} [DecidableEq X] {n : ℕ} (x : Fin n → X) (Q : X → ℝ) : Prop :=
  ∀ a, (((Finset.univ.filter fun i => x i = a).card : ℕ) : ℝ) = (n : ℝ) * Q a

/-- `Q` is an `n`-type (p. 10): a probability vector with `n·Q(a) ∈ ℤ_{≥0}` for every `a`. -/
def IsNType {X : Type*} [Fintype X] (n : ℕ) (Q : X → ℝ) : Prop :=
  (∀ a, 0 ≤ Q a) ∧ (∑ a, Q a = 1) ∧ ∀ a, ∃ k : ℕ, (n : ℝ) * Q a = k

/-- The type class `T^n_Q = {xⁿ : P_{xⁿ} = Q}` (p. 10). -/
noncomputable def typeClass {X : Type*} [Fintype X] [DecidableEq X] (n : ℕ) (Q : X → ℝ) :
    Finset (Fin n → X) :=
  by classical exact Finset.univ.filter fun x => HasType x Q

/-- A probability vector on `X`. -/
def IsProb {X : Type*} [Fintype X] (P : X → ℝ) : Prop :=
  (∀ a, 0 ≤ P a) ∧ ∑ a, P a = 1

/-- Unitary invariance of a decoder (eq. (4), p. 3): `(U^†)^{⊗n} Λₘ U^{⊗n} = Λₘ` for every
unitary `U` on `ℂ^H` and every message `m`. -/
def IsUnitaryInvariant {ι H : Type*} [Fintype H] [DecidableEq H] {n : ℕ}
    (Λ : ι → Matrix (Fin n → H) (Fin n → H) ℂ) : Prop :=
  ∀ U ∈ unitary (Matrix H H ℂ), ∀ m, (tensorPow U n)ᴴ * Λ m * tensorPow U n = Λ m

/-- The permuted string `(π • xⁿ)ᵢ = x_{π⁻¹ i}`. -/
def permString {X : Type*} {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n → X) : Fin n → X :=
  x ∘ π.symm

/-- The unitary `U_π` permuting the `n` tensor factors of `(ℂ^H)^{⊗n}`: `(U_π)_{j,j'} = 1` iff
`j' = j ∘ π`. With this convention `U_π ρ_{xⁿ} U_π^† = ρ_{π • xⁿ}` (`permString`). -/
def permOp {H : Type*} [DecidableEq H] {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Matrix (Fin n → H) (Fin n → H) ℂ :=
  fun j j' => if j' = j ∘ π then 1 else 0

/-- The operator norm `‖A‖` (largest singular value) of a square matrix. -/
noncomputable def opNorm {H : Type*} [Fintype H] [DecidableEq H] (A : Matrix H H ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := H) (𝕜 := ℂ) A‖

/-- The real power `A^t` of a Hermitian matrix by the continuous functional calculus (eigenvalue
`λ ↦ λ^t`, `Real.rpow`). Used only on positive semidefinite matrices, and with `t < 0` only on
positive definite ones. -/
noncomputable def mpow {H : Type*} [Fintype H] [DecidableEq H] (A : Matrix H H ℂ) (t : ℝ) :
    Matrix H H ℂ :=
  cfc (fun x : ℝ => x ^ t) A

/-- `Re Tr[A]`. -/
def retr {H : Type*} [Fintype H] (A : Matrix H H ℂ) : ℝ := A.trace.re

end UnivCQCoding


