-- Prove2me | Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
-- name    : SuperaddPerm_QuantumBasics
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:31:08.988653+00:00
-- url     : https://prove2.me/theorems/2ddafb78-a46d-5532-9996-a7af4189b07e
-- title:
--   Density matrices, von Neumann entropy (nats), fidelity, Stinespring channels, $H_{\min}$, $\psi^+_n$, $K_{k,t}$, $H^*(k,t)$, $\Delta_{k,t}$, support functions, $d_{\to,T}$, $\Omega_k$
-- statement:
--   Finite-dimensional quantum information used throughout the paper.
--
--   - $D_n=\{\rho\in M_n:\rho\ge0,\ \operatorname{Tr}\rho=1\}$; the **von Neumann entropy** $H(\rho)=-\operatorname{Tr}\rho\log\rho=\sum_i-\lambda_i\log\lambda_i$ with the natural logarithm and $0\log0=0$ (Eq. (1)) is the published `WolfAreaLaw.entropy`.
--   - The operator norm $\|A\|$ (on $\mathbb C^n$ with the Euclidean norm), the positive square root $\sqrt X$, the trace norm $\|X\|_1=\operatorname{Tr}\sqrt{X^*X}$ and the **squared fidelity** $F(\rho,\sigma)=\|\sqrt\rho\sqrt\sigma\|_1^2$ (p. 4).
--   - The partial trace over an environment, the **Stinespring channel** $\Phi_J(X)=\operatorname{Tr}_E(JXJ^*)$ of a matrix $J:\mathbb C^\iota\to\mathbb C^\kappa\otimes\mathbb C^\varepsilon$ (a channel when $J^*J=1$), its **conjugate** $\Phi_{\bar J}$ (entrywise conjugate isometry, i.e. conjugate Kraus operators), and the tensor product $\Phi_{J_1}\otimes\Phi_{J_2}=\Phi_{J_1\otimes J_2}$.
--   - The **minimum output entropy** $H_{\min}(\Phi)=\inf_{\rho\in D}H(\Phi(\rho))$ (Eq. (1)).
--   - The **maximally entangled state** $\psi^+_n=|\Omega_n\rangle\langle\Omega_n|$, $\Omega_n=n^{-1/2}\sum_je_j\otimes e_j$.
--   - The **free-compression output body** $K_{k,t}=\{\rho\in D_k:F(\rho,I_k/k)\ge1-t\}$ (Eq. (28)), $H^*(k,t)=\min_{\rho\in K_{k,t}}H(\rho)$, $\rho_{k,t}=t\psi^+_k+(1-t)I_{k^2}/k^2$ and the **entropy defect** $\Delta_{k,t}=2H^*(k,t)-H(\rho_{k,t})$ (Eq. (29)).
--   - The **support function** $h_C(A)=\max_{\rho\in C}\operatorname{Tr}(A\rho)$ of a set of states (Eqs. (19), (44)); the **directed trace distance** $d_{\to,T}(C,D)=\sup_{\rho\in C}\inf_{\sigma\in D}\tfrac12\|\rho-\sigma\|_1$ (Eq. (155)); $h_2(T)=-T\log T-(1-T)\log(1-T)$ and $\Omega_k(T)=h_2(T)+T\log(k-1)$ (Eq. (158)).
--   - For a unital C*-algebra $\mathcal A$: its **states** (linear, $\omega(a^*a)\ge0$, $\omega(1)=1$) and the **output body** $O_\Gamma=\Phi_\Gamma(\mathrm{St}(\mathcal A))$ of a map $\Gamma:M_k\to\mathcal A$, where $\Phi_\Gamma(\omega)$ is the matrix with $\operatorname{Tr}(A\Phi_\Gamma(\omega))=\omega(\Gamma(A))$ (Eqs. (42)-(43)).
--
--   **Formalization Note** The entropy is `WolfAreaLaw.entropy` (natural logarithm; `0` on non-Hermitian input, never used here). $\sqrt X$ is the spectral calculus of a Hermitian matrix. Minima are real `sInf`/`sSup` of nonempty bounded sets of reals ($K_{k,t}$ contains $I_k/k$; entropies are $\ge0$; traces against states are bounded by $\|A\|$).
-- source:
--   B. Lovitz and P. Wu, arXiv:2608.25961v2, Eq. (1), p. 2; p. 4; Eqs. (28)-(29), pp. 7-8; Eqs. (19), (42)-(45), pp. 6, 11; Eqs. (155), (158), p. 23

import Mathlib
import Definitions.hex_92.hex_07.Def_WolfAreaLaw_entropy

/-!
# Finite-dimensional quantum-information layer

B. Lovitz and P. Wu, *Superadditivity of classical communication over quantum channels via random
and deterministic permutations*, arXiv:2608.25961v2.

* density matrices `D_n = {ρ ≥ 0, Tr ρ = 1}` (p. 9, (35));
* von Neumann entropy `H(ρ) = −Tr ρ log ρ` with the **natural** logarithm and `0 log 0 = 0`
  (p. 2, (1)): the published `WolfAreaLaw.entropy`;
* operator norm, positive square root, trace norm `‖X‖₁` and squared fidelity
  `F(ρ, σ) = ‖√ρ √σ‖₁²` (p. 4);
* partial trace, the Stinespring channel `X ↦ Tr_E (J X J*)`, the conjugate isometry `J̄` and
  the tensor product of two Stinespring channels (pp. 2-4, (100));
* the minimum output entropy `Hmin(Φ) = inf_ρ H(Φ(ρ))` of a finite channel (p. 2, (1));
* the maximally entangled state `ψ⁺_n` (p. 4, p. 12);
* the free-compression output body `K_{k,t}`, `H*(k,t)`, `ρ_{k,t}` and `Δ_{k,t}`
  (p. 7 (28), p. 8 (29));
* support functions `h_C(A) = max_{ρ ∈ C} Tr(Aρ)` (p. 6 (19)), the directed trace distance
  `d_{→,T}` (p. 23 (155)), the binary entropy `h₂` and `Ω_k(T) = h₂(T) + T log(k − 1)`
  (p. 23 (158)).
-/

noncomputable section

namespace SuperaddPerm

open Matrix
open scoped ComplexOrder

/-- `ρ ∈ D_n`: `ρ` is positive semidefinite with trace one (p. 9, (35)). -/
def IsDensity {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The operator norm `‖A‖` of a square matrix acting on the Euclidean space `ℂⁿ`. -/
def opNorm {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖

/-- `f(X)` for a Hermitian matrix `X` (spectral calculus); `0` on non-Hermitian input. -/
def hermFun {n : Type*} [Fintype n] [DecidableEq n] (f : ℝ → ℝ) (X : Matrix n n ℂ) :
    Matrix n n ℂ :=
  if h : X.IsHermitian then h.cfc f else 0

/-- The positive square root `√X` of a positive semidefinite matrix. -/
def msqrt {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) : Matrix n n ℂ :=
  hermFun Real.sqrt X

/-- The trace norm `‖X‖₁ = Tr √(X* X)`. -/
def traceNorm {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) : ℝ :=
  (msqrt (Xᴴ * X)).trace.re

/-- The squared fidelity `F(ρ, σ) = ‖√ρ √σ‖₁²` (p. 4). -/
def fidelity {n : Type*} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ) : ℝ :=
  (traceNorm (msqrt ρ * msqrt σ)) ^ 2

/-- The partial trace over the second tensor factor: `(Tr_E X)_{ab} = ∑_e X_{(a,e),(b,e)}`. -/
def ptrace2 {κ ε : Type*} [Fintype ε] (X : Matrix (κ × ε) (κ × ε) ℂ) : Matrix κ κ ℂ :=
  fun a b => ∑ e, X (a, e) (b, e)

/-- The Stinespring channel `Φ_J(X) = Tr_E (J X J*)` of a matrix `J : ℂ^ι → ℂ^κ ⊗ ℂ^ε`; it is a
quantum channel when `J` is an isometry (`J* J = 1`). The first factor `ℂ^κ` is the output. -/
def stinespring {ι κ ε : Type*} [Fintype ι] [Fintype ε] (J : Matrix (κ × ε) ι ℂ)
    (X : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  ptrace2 (J * X * Jᴴ)

/-- The entrywise complex conjugate `J̄` (the isometry of the conjugate channel `Φ̄`, whose Kraus
operators are the entrywise conjugates of those of `Φ`, p. 3 and p. 4). -/
def conjMat {m n : Type*} (J : Matrix m n ℂ) : Matrix m n ℂ :=
  J.map (starRingEnd ℂ)

/-- The isometry `J₁ ⊗ J₂`, regrouped as `ℂ^{ι₁} ⊗ ℂ^{ι₂} → (ℂ^{κ₁} ⊗ ℂ^{κ₂}) ⊗ (ℂ^{ε₁} ⊗ ℂ^{ε₂})`,
so that `stinespring (isoTensor J₁ J₂) = Φ_{J₁} ⊗ Φ_{J₂}` (outputs `κ₁ × κ₂`, environments
traced out). -/
def isoTensor {ι₁ κ₁ ε₁ ι₂ κ₂ ε₂ : Type*} (J₁ : Matrix (κ₁ × ε₁) ι₁ ℂ)
    (J₂ : Matrix (κ₂ × ε₂) ι₂ ℂ) : Matrix ((κ₁ × κ₂) × (ε₁ × ε₂)) (ι₁ × ι₂) ℂ :=
  fun r c => J₁ (r.1.1, r.2.1) c.1 * J₂ (r.1.2, r.2.2) c.2

/-- The minimum output entropy `Hmin(Φ_J) = inf_{ρ ∈ D_ι} H(Φ_J(ρ))` of a finite Stinespring
channel (p. 2, (1)). -/
def hminStine {ι κ ε : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ε]
    (J : Matrix (κ × ε) ι ℂ) : ℝ :=
  sInf ((fun ρ => WolfAreaLaw.entropy (stinespring J ρ)) '' {ρ | IsDensity ρ})

/-- The maximally entangled state `ψ⁺_n = |Ω_n⟩⟨Ω_n|`, `Ω_n = n^{-1/2} ∑_j e_j ⊗ e_j`
(p. 4, p. 12). -/
def maxEnt (n : Type*) [Fintype n] [DecidableEq n] : Matrix (n × n) (n × n) ℂ :=
  fun a b => if a.1 = a.2 ∧ b.1 = b.2 then ((Fintype.card n : ℂ))⁻¹ else 0

/-- The free-compression output body `K_{k,t} = {ρ ∈ D_k : F(ρ, I_k/k) ≥ 1 − t}` (p. 7, (28)). -/
def Kbody (k : ℕ) (t : ℝ) : Set (Matrix (Fin k) (Fin k) ℂ) :=
  {ρ | IsDensity ρ ∧ 1 - t ≤ fidelity ρ (((k : ℂ))⁻¹ • (1 : Matrix (Fin k) (Fin k) ℂ))}

/-- `H*(k,t) = min_{ρ ∈ K_{k,t}} H(ρ)` (p. 8). -/
def Hstar (k : ℕ) (t : ℝ) : ℝ :=
  sInf (WolfAreaLaw.entropy '' Kbody k t)

/-- `ρ_{k,t} = t ψ⁺_k + (1 − t) I_{k²}/k²` (p. 4, (9)). -/
def rhoKT (k : ℕ) (t : ℝ) : Matrix (Fin k × Fin k) (Fin k × Fin k) ℂ :=
  (t : ℂ) • maxEnt (Fin k) + (((1 - t) / (k : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ)

/-- The limiting entropy defect `Δ_{k,t} = 2 H*(k,t) − H(t ψ⁺_k + (1 − t) I_{k²}/k²)`
(p. 8, (29)). -/
def Delta (k : ℕ) (t : ℝ) : ℝ :=
  2 * Hstar k t - WolfAreaLaw.entropy (rhoKT k t)

/-- The support function `h_C(A) = max_{ρ ∈ C} Tr(Aρ)` of a set of `k × k` states, at a
self-adjoint `A` (p. 6, (19); p. 11, (44)). -/
def supportFn {k : ℕ} (C : Set (Matrix (Fin k) (Fin k) ℂ)) (A : Matrix (Fin k) (Fin k) ℂ) : ℝ :=
  sSup ((fun ρ => (A * ρ).trace.re) '' C)

/-- The directed trace distance `d_{→,T}(C, D) = sup_{ρ ∈ C} inf_{σ ∈ D} ½ ‖ρ − σ‖₁`
(p. 23, (155)). -/
def dirTraceDist {k : ℕ} (C D : Set (Matrix (Fin k) (Fin k) ℂ)) : ℝ :=
  sSup ((fun ρ => sInf ((fun σ => traceNorm (ρ - σ) / 2) '' D)) '' C)

/-- A state of a unital C*-algebra `𝒜` (p. 9, (35)): a linear functional `ω` with
`ω(a* a) ≥ 0` for every `a` and `ω(1) = 1`. -/
def IsCStarState {𝒜 : Type*} [CStarAlgebra 𝒜] (ω : 𝒜 →ₗ[ℂ] ℂ) : Prop :=
  (∀ a : 𝒜, 0 ≤ ω (star a * a)) ∧ ω 1 = 1

/-- The output body `O_Γ = Φ_Γ(St(𝒜)) ⊆ D_k` of a Heisenberg map `Γ : M_k → 𝒜` into a unital
C*-algebra (p. 11, (42)-(43)): the matrices `ρ` with `Tr(Aρ) = ω(Γ(A))`, i.e.
`ρ_{ij} = ω(Γ(E_{ji}))`, for the states `ω` of `𝒜`. -/
def cstarOutputBody {k : ℕ} {𝒜 : Type*} [CStarAlgebra 𝒜]
    (Γ : CStarMatrix (Fin k) (Fin k) ℂ →ₗ[ℂ] 𝒜) : Set (Matrix (Fin k) (Fin k) ℂ) :=
  {ρ | ∃ ω : 𝒜 →ₗ[ℂ] ℂ, IsCStarState ω ∧
    ρ = fun i j => ω (Γ (CStarMatrix.ofMatrix (Matrix.single j i 1)))}

/-- The binary entropy `h₂(T) = −T log T − (1 − T) log(1 − T)` (natural log, `0 log 0 = 0`). -/
def h2 (T : ℝ) : ℝ :=
  Real.negMulLog T + Real.negMulLog (1 - T)

/-- `Ω_k(T) = h₂(T) + T log(k − 1)` (p. 23, (158)). -/
def OmegaK (k : ℕ) (T : ℝ) : ℝ :=
  h2 T + T * Real.log ((k : ℝ) - 1)

end SuperaddPerm


