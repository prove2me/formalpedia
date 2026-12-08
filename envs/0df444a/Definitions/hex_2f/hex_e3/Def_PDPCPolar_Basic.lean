-- Prove2me | Definitions.hex_2f.hex_e3.Def_PDPCPolar_Basic
-- name    : PDPCPolar_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:15:03.767508+00:00
-- url     : https://prove2.me/theorems/2fe33fb4-0155-507c-871f-d6f0daa31f7f
-- title:
--   Qudits over $\mathbb F_d$: Fourier transform, generalized Pauli $Z$, root fidelity, POVMs, conditional entropy in bits, $h_2$ and $g$
-- statement:
--   Let $d$ be prime and $\mathbb F_d=\mathbb Z/d\mathbb Z$. A qudit is $\mathbb C^{\mathbb F_d}$ with orthonormal basis $\{|z\rangle\}_{z\in\mathbb F_d}$; $m$ qudits are indexed by $\mathbb F_d^m$. Vectors of a finite system $\iota$ are functions $\iota\to\mathbb C$, operators are matrices, composite systems are products (left factor first). Entropies and logarithms are base 2 (p. 4).
--
--   * $\omega=e^{2\pi i/d}$, the Fourier transform $F=d^{-1/2}\sum_{y,z}\omega^{yz}|y\rangle\langle z|$, the Fourier basis $|\tilde x\rangle=F|x\rangle$ (p. 4).
--   * $Z^x=\sum_k\omega^{xk}|k\rangle\langle k|$ (p. 7); on $m$ qudits $Z^{x^m}$ is diagonal with entries $\omega^{x^m\cdot a^m}$.
--   * $|\psi\rangle\langle\psi|$, unit vectors, $\langle\varphi|\psi\rangle$, the square root $\sqrt A$ of a positive semidefinite matrix.
--   * The trace norm $\|A\|_1=\operatorname{Tr}\sqrt{A^\dagger A}$ and the **root fidelity** $F(\rho,\sigma)=\|\sqrt\rho\sqrt\sigma\|_1$ (p. 4; not squared).
--   * POVMs (positive semidefinite elements summing to $I$), projective measurements (POVMs of projectors), probability vectors.
--   * $H(A|B)_\sigma=H(AB)_\sigma-H(B)_\sigma$ and $-H(A|B)_\sigma$ for a state on $A\otimes B$, with the published von Neumann entropy in bits.
--   * The maximally entangled state $|\Phi\rangle=d^{-k/2}\sum_{u\in\mathbb F_d^k}|u\rangle|u\rangle$ of $k$ qudit pairs.
--   * $h_2(x)=-x\log_2x-(1-x)\log_2(1-x)$ and $g(x)=(x+1)\log_2(x+1)-x\log_2x$ (Eq. (14)), with $0\log0=0$.
--
--   **Formalization Note.** $\omega^x$ for $x\in\mathbb F_d$ uses the representative $x\in\{0,\dots,d-1\}$ (well defined since $\omega^d=1$). Square roots use the continuous functional calculus and are applied only to positive semidefinite matrices. The entropy and partial traces are those of the published `ZeroCapacityChannels.Basics`.
-- source:
--   Mandal, Piveteau, Pfister, Renes, Efficient capacity-achieving entanglement generation with application to pure-loss Bosonic channels, arXiv:2610.03674v1, Sec. 2.1, p. 4; Lemma 2, p. 5; Sec. 3.1, p. 7; Eq. (14), p. 6

import Mathlib
import Definitions.hex_06.hex_80.Def_ZeroCapacityChannels_Basics

open Matrix
open scoped ComplexOrder

noncomputable section

namespace PDPCPolar

/-!
# Qudits over `F_d`, the Fourier transform, generalized Pauli `Z`, root fidelity, POVMs and
# entropies in bits

Mandal, Piveteau, Pfister, Renes, *Efficient capacity-achieving entanglement generation with
application to pure-loss Bosonic channels*, arXiv:2610.03674v1, Sec. 2.1 (p. 4), Lemma 2 (p. 5),
Sec. 3.1 (p. 7), Eq. (14) (p. 6).

Conventions (p. 4). `d` is a prime and `F_d = ZMod d`; a qudit is `ℂ^{F_d}` with orthonormal basis
`{|z⟩}_{z ∈ F_d}`. A vector on a finite system `ι` is `ι → ℂ`, an operator is `Matrix ι ι ℂ`, and
a composite system is a product type (left factor first). `m` qudits are indexed by
`Fin m → ZMod d`. Entropies and logarithms are base 2 (`ZeroCapacityChannels.vnEntropy`, the
published von Neumann entropy in bits). The fidelity is the **root fidelity**
`F(ρ, σ) = ‖√ρ √σ‖₁` (p. 4), not its square.

* `omega d = e^{2πi/d}`; `omegaPow x = ω^x` for `x ∈ F_d` (well defined since `ω^d = 1`).
* `fourier d` is `F = d^{-1/2} ∑_{y,z} ω^{yz} |y⟩⟨z|`; the Fourier basis is `|x̃⟩ = F|x⟩`.
* `zPow x = Z^x` with `Z = ∑_k ω^k |k⟩⟨k|`; on `m` qudits `Z^{x^m} = ⊗_t Z^{x_t}` is diagonal with
  entries `ω^{x^m · a^m}` (`dotF`).
* `pureDens ψ = |ψ⟩⟨ψ|`; `IsUnitVec ψ`: `⟨ψ|ψ⟩ = 1`.
* `msqrt A = √A` (continuous functional calculus; used on positive semidefinite matrices).
* `trNorm A = ‖A‖₁ = Tr √(A†A)`; `rootFid ρ σ = ‖√ρ √σ‖₁`.
* `IsPOVM M`: every `M k ⪰ 0` and `∑_k M k = I`; `IsProjMeas M`: a POVM of projectors.
* `IsProbVec p`: `p ≥ 0`, `∑ p = 1`.
* `condEnt σ = H(A|B)_σ = H(AB)_σ − H(B)_σ` for `σ` on `A × B`; `negCondEnt σ = −H(A|B)_σ`, the
  coherent information of the state.
* `maxEnt κ`: the maximally entangled state `|Φ⟩ = d^{-|κ|/2} ∑_u |u⟩|u⟩` of `|κ|` qudit pairs.
* `h2 x` is the binary entropy in bits; `gfun x = (x+1) log₂(x+1) − x log₂ x` (Eq. (14)).
-/

/-- `ω = e^{2πi/d}`. -/
def omega (d : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)

/-- `ω^x` for `x ∈ F_d` (through the representative `x.val ∈ {0, …, d−1}`; `ω^d = 1`). -/
def omegaPow {d : ℕ} (x : ZMod d) : ℂ := omega d ^ x.val

/-- The `d`-ary Fourier transform `F = d^{-1/2} ∑_{y,z} ω^{yz} |y⟩⟨z|` (p. 4). -/
def fourier (d : ℕ) : Matrix (ZMod d) (ZMod d) ℂ :=
  fun y z => ((Real.sqrt d)⁻¹ : ℂ) * omegaPow (y * z)

/-- The generalized Pauli operator `Z^x = ∑_k ω^{xk} |k⟩⟨k|` (`Z = ∑_k ω^k |k⟩⟨k|`, p. 7). -/
def zPow {d : ℕ} (x : ZMod d) : Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.diagonal fun k => omegaPow (x * k)

/-- The `F_d`-valued dot product `x^m · a^m = ∑_t x_t a_t`; `Z^{x^m}` on `m` qudits is the
diagonal matrix with entries `ω^{x^m · a^m}`. -/
def dotF {d : ℕ} {κ : Type} [Fintype κ] (x a : κ → ZMod d) : ZMod d := ∑ t, x t * a t

/-- `|ψ⟩⟨ψ|`. -/
def pureDens {ι : Type} (ψ : ι → ℂ) : Matrix ι ι ℂ := vecMulVec ψ (star ψ)

/-- A unit vector: `⟨ψ|ψ⟩ = 1`. -/
def IsUnitVec {ι : Type} [Fintype ι] (ψ : ι → ℂ) : Prop := star ψ ⬝ᵥ ψ = 1

/-- The inner product `⟨φ|ψ⟩` (antilinear in `φ`). -/
def braket {ι : Type} [Fintype ι] (φ ψ : ι → ℂ) : ℂ := star φ ⬝ᵥ ψ

/-- Square root `√A` of a positive semidefinite matrix (continuous functional calculus). -/
def msqrt {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc Real.sqrt A

/-- Trace norm `‖A‖₁ = Tr √(A†A)` (sum of the singular values). -/
def trNorm {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  (msqrt (Aᴴ * A)).trace.re

/-- Root fidelity `F(ρ, σ) = ‖√ρ √σ‖₁` (p. 4; not squared). -/
def rootFid {ι : Type} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) : ℝ :=
  trNorm (msqrt ρ * msqrt σ)

/-- A POVM with outcomes `κ`: positive semidefinite elements summing to the identity. -/
def IsPOVM {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq ι] (M : κ → Matrix ι ι ℂ) : Prop :=
  (∀ k, (M k).PosSemidef) ∧ ∑ k, M k = 1

/-- A projective measurement: a POVM whose elements are (orthogonal) projectors. -/
def IsProjMeas {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq ι] (M : κ → Matrix ι ι ℂ) :
    Prop :=
  IsPOVM M ∧ ∀ k, M k * M k = M k

/-- A probability vector. -/
def IsProbVec {κ : Type} [Fintype κ] (p : κ → ℝ) : Prop :=
  (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1

/-- `H(A|B)_σ = H(AB)_σ − H(B)_σ` (bits) for a state `σ` on `A × B`. -/
def condEnt {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (σ : Matrix (α × β) (α × β) ℂ) : ℝ :=
  ZeroCapacityChannels.vnEntropy σ - ZeroCapacityChannels.vnEntropy (ZeroCapacityChannels.ptraceLeft σ)

/-- `−H(A|B)_σ = H(B)_σ − H(AB)_σ`, the coherent information of the state `σ_AB`. -/
def negCondEnt {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (σ : Matrix (α × β) (α × β) ℂ) : ℝ :=
  -condEnt σ

/-- The maximally entangled state `|Φ⟩ = d^{-|κ|/2} ∑_{u ∈ F_d^κ} |u⟩|u⟩` of `|κ|` qudit pairs
(`κ` indexes the pairs). -/
def maxEnt (d : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ] :
    (κ → ZMod d) × (κ → ZMod d) → ℂ :=
  fun uv => if uv.1 = uv.2 then ((Real.sqrt ((d : ℝ) ^ Fintype.card κ))⁻¹ : ℂ) else 0

/-- Binary entropy in bits `h₂(x) = −x log₂ x − (1−x) log₂ (1−x)` (`0 log 0 = 0`). -/
def h2 (x : ℝ) : ℝ := Real.binEntropy x / Real.log 2

/-- `g(x) = (x+1) log₂(x+1) − x log₂ x` (Eq. (14), p. 6); `g(0) = 0`. -/
def gfun (x : ℝ) : ℝ := (x + 1) * Real.logb 2 (x + 1) - x * Real.logb 2 x

end PDPCPolar


