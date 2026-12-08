-- Prove2me | Definitions.hex_fd.hex_e1.Def_OneBitRenyi_Channel
-- name    : OneBitRenyi_Channel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:05.425545+00:00
-- url     : https://prove2.me/theorems/fde11f28-0470-54d8-8a5f-251c01b6eeac
-- title:
--   The branch channel $\Phi_W(X)=\frac1K[\mathrm{Tr}(W_sXW_t^*)]_{s,t}$, $\Phi\otimes\Psi$, partial traces, the Bell vector $|\Omega_m\rangle$, $Z_\Phi$ and the Bell gap $\Delta^\Omega_p$
-- statement:
--   For a tuple $W=(W_s)_{s\in\iota}$ of $m\times m$ matrices, $K=|\iota|$,
--
--   $$
--   \Phi_W(X)=\frac1K\big[\mathrm{Tr}(W_sXW_t^*)\big]_{s,t\in\iota}\qquad\text{(Eq. (4))}.
--   $$
--
--   For a real orthogonal representation $\pi$ of a group and a finite branch set $S$, $\Phi_\pi=\Phi_{(\pi(s))_{s\in S}}$, the real matrices viewed in $M_m(\mathbb C)$. The tensor product $\Phi\otimes\Psi$ of two linear maps acts on $M_n\otimes M_{n'}$ by $(\Phi\otimes\Psi)(X)=\sum X_{(a,c),(b,e)}\,\Phi(E_{ab})\otimes\Psi(E_{ce})$. The Bell vector is $|\Omega_m\rangle=m^{-1/2}\sum_a|a\rangle\otimes|a\rangle$ (Eq. (6)),
--
--   $$
--   Z_\Phi=\Phi^{\otimes2}(|\Omega_m\rangle\langle\Omega_m|),\qquad \Delta^\Omega_p(\Phi)=2H_{\min,p}(\Phi)-H_p(Z_\Phi)\qquad\text{(Eq. (7))}.
--   $$
--
--   $\mathrm{Tr}_L$ and $\mathrm{Tr}_K$ are the partial traces on $M_{K\otimes L}$.
--
--   **Formalization Note** Maps are functions on matrices; `tensorMap` is defined through matrix units, which is the tensor product for linear maps such as $\Phi_W$. The index set of $\mathbb C^S$ is the subtype of the finset $S$, so $K=|S|$.
-- source:
--   G. Zhen, C. Zhu, R. Chen, X. Wang, Almost One Bit Violation of Minimum-Output Rényi Entropy Additivity Simultaneously at All Orders, arXiv:2609.18747v1, Section 2.1, p. 4, Eqs. (2)–(7); Section 4.2, p. 11

import Mathlib
import Definitions.hex_ef.hex_7b.Def_OneBitRenyi_Renyi

open Matrix
open scoped ENNReal ComplexOrder

/-!
# The branch channel `Φ_W`, tensor products of maps, partial traces, the Bell vector,
# `Z_Φ` and the Bell gap `Δ^Ω_p`

arXiv:2609.18747v1, Section 2.1, pp. 4 (Eqs. (2)–(7)); Section 4.1, p. 10; Section 4.2, p. 11.

For a tuple of `m × m` matrices `W = (W_s)_{s ∈ ι}` with `K = |ι|`,
`Φ_W(X) = (1/K) [Tr(W_s X W_t*)]_{s,t}` (Eq. (4)); for a real orthogonal representation `π` and a
branch set `S` the channel is `Φ_π = Φ_{(π(s))_{s ∈ S}}`, the real matrices viewed in `M_m(C)`.
The tensor product `Φ ⊗ Ψ` of two linear maps is given on `M_n ⊗ M_{n'}` (Kronecker index `n × n'`)
by its values on matrix units, `(Φ ⊗ Ψ)(X) = Σ X_{(a,c),(b,e)} Φ(E_ab) ⊗ Ψ(E_ce)`.
`|Ω_m⟩ = m^{-1/2} Σ_a |a⟩ ⊗ |a⟩` (Eq. (6)), `Z_Φ = Φ^{⊗2}(|Ω_m⟩⟨Ω_m|)` and
`Δ^Ω_p(Φ) = 2 H_{min,p}(Φ) − H_p(Z_Φ)` (Eq. (7)).
-/

namespace OneBitRenyi

noncomputable section

/-- `Φ_W(X) = (1/K) [Tr(W_s X W_t^*)]_{s,t ∈ ι}`, `K = |ι|` (Eq. (4), and Section 4.1 with indices
`1, …, K`). -/
def phiW {ι n : Type*} [Fintype ι] [Fintype n] (W : ι → Matrix n n ℂ) (X : Matrix n n ℂ) :
    Matrix ι ι ℂ :=
  ((Fintype.card ι : ℂ)⁻¹) • Matrix.of fun s t => (W s * X * (W t)ᴴ).trace

/-- A real matrix viewed as a complex matrix. -/
def cplx {n : Type*} (O : Matrix n n ℝ) : Matrix n n ℂ := O.map (fun x => (x : ℂ))

/-- The channel `Φ_π(X) = (1/K)[Tr(W_s X W_t^*)]_{s,t ∈ S}` with `W_s = π(s)` real (Eq. (4), and
Section 4.2 for a general group and branch set `S`). -/
def chanRep {Γ n : Type*} [Fintype n] (S : Finset Γ) (π : Γ → Matrix n n ℝ) :
    Matrix n n ℂ → Matrix S S ℂ :=
  phiW (fun s : S => cplx (π s))

/-- The tensor product `Φ ⊗ Ψ` of two maps (linear in the applications), defined through matrix
units: `(Φ ⊗ Ψ)(X) = Σ_{a,b,c,e} X_{(a,c),(b,e)} Φ(E_ab) ⊗ Ψ(E_ce)`. -/
def tensorMap {n n' k k' : Type*} [Fintype n] [Fintype n'] [DecidableEq n] [DecidableEq n']
    (Φ : Matrix n n ℂ → Matrix k k ℂ) (Ψ : Matrix n' n' ℂ → Matrix k' k' ℂ)
    (X : Matrix (n × n') (n × n') ℂ) : Matrix (k × k') (k × k') ℂ :=
  ∑ a, ∑ b, ∑ c, ∑ e,
    X (a, c) (b, e) • Matrix.kroneckerMap (· * ·) (Φ (Matrix.single a b 1)) (Ψ (Matrix.single c e 1))

/-- The rank-one projector `|x⟩⟨x|`. -/
def pureState {n : Type*} (x : n → ℂ) : Matrix n n ℂ := Matrix.vecMulVec x (star x)

/-- The normalized Bell vector `|Ω_m⟩ = m^{-1/2} Σ_a |a⟩ ⊗ |a⟩`, `m = |n|` (Eq. (6)). -/
def bellVec (n : Type*) [Fintype n] [DecidableEq n] : n × n → ℂ :=
  fun x => if x.1 = x.2 then ((Real.sqrt (Fintype.card n) : ℝ) : ℂ)⁻¹ else 0

/-- `Z_Φ = Φ^{⊗2}(|Ω_m⟩⟨Ω_m|)` (Eq. (7)). -/
def Zmat {n k : Type*} [Fintype n] [DecidableEq n] (Φ : Matrix n n ℂ → Matrix k k ℂ) :
    Matrix (k × k) (k × k) ℂ :=
  tensorMap Φ Φ (pureState (bellVec n))

/-- The Bell-witness gap `Δ^Ω_p(Φ) = 2 H_{min,p}(Φ) − H_p(Z_Φ)` (Eq. (7)). -/
def bellGap {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] (p : ℝ≥0∞)
    (Φ : Matrix n n ℂ → Matrix k k ℂ) : ℝ :=
  2 * Hmin p Φ - renyi p (Zmat Φ)

/-- Partial trace over the second factor, `Tr_L : M_{K ⊗ L} → M_K`. -/
def ptraceSnd {k l : Type*} [Fintype l] (X : Matrix (k × l) (k × l) ℂ) : Matrix k k ℂ :=
  Matrix.of fun a b => ∑ c, X (a, c) (b, c)

/-- Partial trace over the first factor, `Tr_K : M_{K ⊗ L} → M_L`. -/
def ptraceFst {k l : Type*} [Fintype k] (X : Matrix (k × l) (k × l) ℂ) : Matrix l l ℂ :=
  Matrix.of fun a b => ∑ c, X (c, a) (c, b)

end

end OneBitRenyi


