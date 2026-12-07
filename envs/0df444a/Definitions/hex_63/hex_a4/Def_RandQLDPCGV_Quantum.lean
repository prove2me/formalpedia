-- Prove2me | Definitions.hex_63.hex_a4.Def_RandQLDPCGV_Quantum
-- name    : RandQLDPCGV_Quantum
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:12.874489+00:00
-- url     : https://prove2.me/theorems/63a43b83-e52b-581d-9e65-e13fa10a9996
-- title:
--   Qudit Pauli operators, Kraus channels, entanglement fidelity, Pauli part $P_{\mathcal N}$, shifted codes $C_s$
-- statement:
--   The $N$-qudit Hilbert space is $\mathbb C^{\mathbb F_p^N}$ with basis $|x\rangle$. For $u=(a,b)\in\mathbb F_p^{2N}$ the **Pauli operator** is $P(u)=c\,X(a)Z(b)$ with $X(a)Z(b)|x\rangle=\omega_p^{\langle b,x\rangle}|x+a\rangle$, $\omega_p=e^{2\pi i/p}$, and $P(u)=\bigotimes_iP(u_i)$.
--
--   A **channel** is a finite family of Kraus operators $\{K_j\}$ with $\sum_jK_j^\dagger K_j=I$; $\mathcal N^{\otimes N}$ has Kraus operators $K_{j_1}\otimes\cdots\otimes K_{j_N}$ and $\mathcal R\circ\mathcal Q$ has Kraus operators $B_iK_j$. Expanding $K_j=\sum_ac_{j,a}P(a)$, the **Pauli part** is $P_{\mathcal N}(a)=\sum_j|c_{j,a}|^2$ and $\mathcal N_P(\sigma)=\sum_aP_{\mathcal N}(a)P(a)\sigma P(a)^\dagger$; $H_p(P_{\mathcal N})=-\sum_aP_{\mathcal N}(a)\log_pP_{\mathcal N}(a)$.
--
--   The **entanglement fidelity** of a state $\sigma$ through $\mathcal Q=\{K_j\}$ is $F_e(\sigma,\mathcal Q)=\sum_j|\mathrm{Tr}(\sigma K_j)|^2$ (Definition 3.10), and $F_e(C,\mathcal Q)=F_e(\sigma(C),\mathcal Q)$ with $\sigma(C)$ the maximally mixed state on the subspace $C$. For $u_1,\dots,u_t\in\mathbb F_p^{2N}$ and $s\in\mathbb F_p^t$ the **shifted code** is
--   $$C_s=\{|\psi\rangle:P(u_j)|\psi\rangle=\omega_p^{s_j}|\psi\rangle\ \forall j\in[t]\},$$
--   and the **syndrome** of $v$ is $(\langle v,u_j\rangle_{\rm sym})_j$.
--
--   These are the objects of Hamada's reduction from general memoryless channels to Pauli channels.
--
--   **Formalization Note** The paper fixes $P(a,b)=X(a)Z(b)$ only up to a phase. Here the phase is fixed: $c=1$ for odd $p$ and $c=i^{a\cdot b}$ for $p=2$ (so that $P(1,1)=iXZ=Y$). With this choice every $P(u)$ has order $p$ and the joint eigenspaces $C_s$ of independent commuting Paulis have dimension $p^{N-t}$; with $c=1$ and $p=2$, $(XZ)^2=-I$ and $C_s$ could be $\{0\}$. The phase changes no commutation relation and no $|c_{j,a}|^2$. $\sigma(C)$ is $(\dim C)^{-1}$ times the orthogonal projector onto $C$, and $c_a=p^{-1}\mathrm{Tr}(P(a)^\dagger K)$.
-- source:
--   Mittal, Srivastava, Tulsiani, Wootters, Random Quantum LDPC Codes Approaching the Gilbert–Varshamov Bound, arXiv:2610.02648v1, Section 2.1 p. 7 (PDF 9); general memoryless channels and Definition 3.10, p. 14 (PDF 16); shifted codes and Eq. (3), p. 15 (PDF 17); H_p, Corollary 3.12, p. 16 (PDF 18)

import Mathlib
import Definitions.hex_52.hex_ea.Def_RandQLDPCGV_Symplectic

/-!
# Qudit Pauli operators, Kraus channels, entanglement fidelity, Pauli part, shifted codes

Mittal, Srivastava, Tulsiani, Wootters, arXiv:2610.02648v1: the Pauli operators `X(a)Z(b)`
(Section 2.1, p. 7, PDF 9, with `q = p`), general memoryless channels, their Kraus operators and
Pauli part `N_P`, `P_N(a) = ∑_j |c_{j,a}|²` (p. 14, PDF 16), Definition 3.10 (entanglement fidelity
and the maximally mixed state on a code, p. 14), the shifted codes `C_s` and Eq. (3) (p. 15,
PDF 17), `H_p(P_N) = H_2(P_N)/log_2 p` (Corollary 3.12, p. 16).

**Formalization Note.**
* The `N`-qudit Hilbert space is `ℂ^{F_p^N}` (`ι` the qudits); operators are complex matrices
  indexed by `ι → ZMod p`; `|x⟩` is the standard basis vector at `x`.
* The paper fixes `P(a,b) = X(a)Z(b)` only "up to a scalar phase", `X(a)Z(b)|x⟩ = ω_p^{⟨b,x⟩}|x + a⟩`.
  The phase is fixed here so that every `P(u)` has order `p` and the eigenvalue equations
  `P(u_j)|ψ⟩ = ω_p^{s_j}|ψ⟩` define codes of the right dimension: for odd `p`, `P(a,b) = X(a)Z(b)`;
  for `p = 2`, `P(a,b) = i^{a·b} X(a)Z(b)` (Hermitian; without the phase `X Z` squares to `−I` and
  `C_s` would be `{0}`). The phase affects no commutation relation and no `|c_{j,a}|²`.
* A channel is a finite Kraus family `{K_j}` with `∑ K_j† K_j = I`; `N^{⊗N}` has the Kraus operators
  `K_{j_1} ⊗ ⋯ ⊗ K_{j_N}`; `R ∘ Q` has the Kraus operators `B_i K_j`.
* `σ(C)` is `(dim C)^{-1}` times the orthogonal projector onto `C` (= `(1/dim C) ∑_{v∈B} |v⟩⟨v|`
  for any orthonormal basis `B` of `C`).
-/

namespace RandQLDPCGV

open scoped BigOperators
open Matrix

section Pauli

variable {p : ℕ} [NeZero p]

/-- `ω_p = e^{2πi/p}`. -/
noncomputable def omega (p : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)

/-- The phase fixing `P(a,b)`: `i^{a·b}` for `p = 2`, `1` for odd `p`. -/
noncomputable def pauliPhase (p : ℕ) (a b : ZMod p) : ℂ :=
  if p = 2 then Complex.I ^ (a.val * b.val) else 1

/-- The single-qudit Pauli `P(a,b) = phase · X(a)Z(b)`, `X(a)Z(b)|x⟩ = ω_p^{bx}|x + a⟩`. -/
noncomputable def pauli1 (u : ZMod p × ZMod p) : Matrix (ZMod p) (ZMod p) ℂ :=
  fun y x => if y = x + u.1 then pauliPhase p u.1 u.2 * omega p ^ (u.2 * x).val else 0

/-- The `N`-qudit Pauli `P(u) = ⊗_i P(u_i)` of `u ∈ F_p^{2N}`. -/
noncomputable def pauliMat {ι : Type*} [Fintype ι] (u : QV p ι) :
    Matrix (ι → ZMod p) (ι → ZMod p) ℂ :=
  fun y x => ∏ i, pauli1 (u i) (y i) (x i)

end Pauli

section Channels

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- A finite Kraus family `{K_j}_j` is a channel (trace preserving): `∑_j K_j† K_j = I`. -/
def IsChannel {κ : Type*} [Fintype κ] (K : κ → Matrix d d ℂ) : Prop :=
  ∑ j, (K j)ᴴ * K j = 1

/-- Kraus operators of the composition `R ∘ Q`: `B_i K_j`. -/
def composeKraus {κ₁ κ₂ : Type*} (B : κ₁ → Matrix d d ℂ) (K : κ₂ → Matrix d d ℂ) :
    κ₁ × κ₂ → Matrix d d ℂ :=
  fun ij => B ij.1 * K ij.2

/-- Definition 3.10: `F_e(σ, Q) = ∑_j |Tr(σ K_j)|²` for the channel `Q` with Kraus operators `K_j`. -/
noncomputable def entFidelity {κ : Type*} [Fintype κ] (σ : Matrix d d ℂ) (K : κ → Matrix d d ℂ) : ℝ :=
  ∑ j, ‖(σ * K j).trace‖ ^ 2

/-- The maximally mixed state `σ(C) = (dim C)^{-1} Π_C` on a code subspace `C ⊆ ℂ^d`
(Definition 3.10), `Π_C` the orthogonal projector onto `C`. -/
noncomputable def codeState (C : Submodule ℂ (EuclideanSpace ℂ d)) : Matrix d d ℂ :=
  ((Module.finrank ℂ C : ℂ)⁻¹) •
    Matrix.toEuclideanLin.symm (C.starProjection : EuclideanSpace ℂ d →ₗ[ℂ] EuclideanSpace ℂ d)

end Channels

section Memoryless

variable {p : ℕ} [NeZero p]

/-- The Kraus operators of `N^{⊗N}` for a single-qudit channel `N` with Kraus operators `K_j`:
`K_{f(1)} ⊗ ⋯ ⊗ K_{f(N)}`, indexed by `f : ι → κ`. -/
def tensorKraus {κ ι : Type*} [Fintype ι] (K : κ → Matrix (ZMod p) (ZMod p) ℂ) :
    (ι → κ) → Matrix (ι → ZMod p) (ι → ZMod p) ℂ :=
  fun f y x => ∏ i, K (f i) (y i) (x i)

/-- The Pauli-basis coefficient `c_a` of a single-qudit operator `K = ∑_a c_a P(a)`:
`c_a = p^{-1} Tr(P(a)† K)` (`Tr(P(a)† P(b)) = p · 1[a = b]`). -/
noncomputable def pauliCoeff (K : Matrix (ZMod p) (ZMod p) ℂ) (a : ZMod p × ZMod p) : ℂ :=
  (p : ℂ)⁻¹ * ((pauli1 a)ᴴ * K).trace

/-- The Pauli part of the channel `N` with Kraus operators `K_j`: `P_N(a) = ∑_j |c_{j,a}|²` (p. 14). -/
noncomputable def pauliPart {κ : Type*} [Fintype κ] (K : κ → Matrix (ZMod p) (ZMod p) ℂ)
    (a : ZMod p × ZMod p) : ℝ :=
  ∑ j, ‖pauliCoeff (K j) a‖ ^ 2

/-- Kraus operators `√(P_N(a)) P(a)` of the Pauli channel `N_P(σ) = ∑_a P_N(a) P(a) σ P(a)†`. -/
noncomputable def pauliPartKraus {κ : Type*} [Fintype κ] (K : κ → Matrix (ZMod p) (ZMod p) ℂ) :
    ZMod p × ZMod p → Matrix (ZMod p) (ZMod p) ℂ :=
  fun a => ((Real.sqrt (pauliPart K a) : ℝ) : ℂ) • pauli1 a

/-- `H_p(P) = −∑_a P(a) log_p P(a) = H_2(P)/log_2 p` (Corollary 3.12). -/
noncomputable def entropyP (p : ℕ) [NeZero p] (P : ZMod p × ZMod p → ℝ) : ℝ :=
  (∑ a, Real.negMulLog (P a)) / Real.log p

/-- The syndrome `s_j = ⟨v, u_j⟩_sym` of `v` with respect to `u_1, …, u_t`. -/
def syndrome {ι : Type*} [Fintype ι] {t : ℕ} (u : Fin t → QV p ι) (v : QV p ι) : Fin t → ZMod p :=
  fun j => symp v (u j)

/-- The shifted code `C_s = {|ψ⟩ : P(u_j)|ψ⟩ = ω_p^{s_j}|ψ⟩ ∀ j ∈ [t]}` (p. 15); `C_0` is the
stabilizer code of `L = span(u_1, …, u_t)`. -/
noncomputable def shiftedCode {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ} (u : Fin t → QV p ι)
    (s : Fin t → ZMod p) : Submodule ℂ (EuclideanSpace ℂ (ι → ZMod p)) :=
  ⨅ j, LinearMap.ker (Matrix.toEuclideanLin (pauliMat (u j)) -
    (omega p ^ (s j).val) • LinearMap.id)

end Memoryless

end RandQLDPCGV


