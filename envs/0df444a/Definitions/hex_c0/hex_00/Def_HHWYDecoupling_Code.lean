-- Prove2me | Definitions.hex_c0.hex_00.Def_HHWYDecoupling_Code
-- name    : HHWYDecoupling_Code
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:12.695997+00:00
-- url     : https://prove2.me/theorems/c0001488-ef65-5dd0-a762-0abb60dcc1ec
-- title:
--   $(Q,n,\epsilon)$ entanglement generation codes, the fidelity $F(|\Phi\rangle,\rho)=\langle\Phi|\rho|\Phi\rangle$ and achievable rates
-- statement:
--   Fix a channel $\mathcal N^{A'\to B}$ by a Stinespring isometry $V_{\mathcal N}:A'\to B\otimes E$; $\mathcal N^{\otimes n}$ is the channel of $V_{\mathcal N}^{\otimes n}$.
--
--   - $|\Phi\rangle^{R\hat R}=K^{-1/2}\sum_{i<K}|i\rangle^R|i\rangle^{\hat R}$ is the maximally entangled unit vector on two $K$-dimensional spaces.
--   - $F(|\phi\rangle,\rho)=\langle\phi|\rho|\phi\rangle$ is the fidelity between a pure and a mixed state.
--   - A **$(Q,n,\epsilon)$ entanglement generation code** with $\dim R=K$ is a unit vector $|\Psi\rangle^{RA'^n}$ (encoding) and a decoding channel $\mathcal D^{B^n\to\hat R}$ with
--   $$F\big(|\Phi\rangle^{R\hat R},(1^R\otimes\mathcal D\circ\mathcal N^{\otimes n})(\Psi^{RA'^n})\big)\ge1-\epsilon.\qquad(1)$$
--   The decoder is given by a Stinespring isometry $W:B^n\to\hat R\otimes\mathbb C^m$ for some $m$, $\mathcal D(X)=\mathrm{Tr}_{\mathbb C^m}WXW^\dagger$.
--   - For a rate $Q$ and $n$ uses, $\dim R=\lceil 2^{nQ}\rceil$ (`codeDim`).
--   - $Q$ is **achievable** if there are $\epsilon_n\to0$ and a $(Q,n,\epsilon_n)$ code for every $n\ge1$.
--
--   **Formalization Note.** By p. 2, the channels $B^n\to\hat R$ are exactly the maps $\mathrm{Tr}_{B'}W(\cdot)W^\dagger$ for isometries $W$ into $\hat R\otimes B'$; every finite environment $B'$ is $\mathbb C^m$. The paper writes $2^{nQ}$ as an integer; the ceiling is used.
-- source:
--   Hayden, Horodecki, Winter, Yard, A decoupling approach to the quantum capacity, arXiv:quant-ph/0702005v2, Sec. 1, pp. 2–3, eq. (1)

import Mathlib
import Definitions.hex_f8.hex_97.Def_HHWYDecoupling_Channel

open Matrix Filter Topology

namespace HHWYDecoupling

/-!
# Entanglement generation codes and achievable rates

Hayden, Horodecki, Winter, Yard, *A decoupling approach to the quantum capacity*,
arXiv:quant-ph/0702005v2, Sec. 1, pp. 2–3, eq. (1).

A channel `N^{A′→B}` is given by a Stinespring extension `V_N : A′ → B ⊗ E` (p. 2); `N^{⊗n}` is the
channel of the isometry `V_N^{⊗n}` (`isoPow`). A decoding channel `D^{B^n→R̂}` is likewise given by
a Stinespring isometry `W : B^n → R̂ ⊗ B′` with a finite environment `B′ = ℂ^m`; by p. 2 these are
exactly the quantum channels `B^n → R̂`.
-/

/-- The maximally entangled unit vector `|Φ⟩^{RR̂} = K^{-1/2} Σ_{i<K} |i⟩^R |i⟩^{R̂}` on two
`K`-dimensional spaces (p. 3; the paper's `K = 2^{nQ}`). -/
noncomputable def maxEntVec (K : ℕ) : Fin K × Fin K → ℂ :=
  fun p => if p.1 = p.2 then ((Real.sqrt K)⁻¹ : ℂ) else 0

/-- The fidelity `F(|ϕ⟩, ρ) = ⟨ϕ|ρ|ϕ⟩` between a pure and a mixed state (p. 3; the squared
convention), as a real number. -/
noncomputable def pureFidelity {ι : Type} [Fintype ι] (ϕ : ι → ℂ) (ρ : Matrix ι ι ℂ) : ℝ :=
  (star ϕ ⬝ᵥ (ρ *ᵥ ϕ)).re

/-- The fidelity in eq. (1) (p. 3) of the encoding `|Ψ⟩^{RA′^n}` (`R = ℂ^K`) and the decoder with
Stinespring isometry `W : B^n → R̂ ⊗ ℂ^m` over `n` uses of the channel of `V_N`:
`F(|Φ⟩^{RR̂}, (1^R ⊗ D ∘ N^{⊗n})(Ψ^{RA′^n}))`. -/
noncomputable def egFidelity {α β ε : Type} [Fintype α] [Fintype β] [Fintype ε]
    (VN : Matrix (β × ε) α ℂ) (n K m : ℕ) (Ψ : Fin K × (Fin n → α) → ℂ)
    (W : Matrix (Fin K × Fin m) (Fin n → β) ℂ) : ℝ :=
  pureFidelity (maxEntVec K)
    (idTensor (fun X => stinespringChannel W (stinespringChannel (isoPow n VN) X)) (ketbra Ψ))

/-- A `(Q, n, ε)` entanglement generation code with `dim R = K` (pp. 2–3): a unit vector
`|Ψ⟩^{RA′^n}` (the encoding) and a decoding channel `D^{B^n→R̂}`, given by its Stinespring
isometry `W : B^n → R̂ ⊗ ℂ^m`, such that the fidelity (1) is at least `1 − ε`. -/
def IsEGCode {α β ε : Type} [Fintype α] [Fintype β] [Fintype ε] [DecidableEq β]
    (VN : Matrix (β × ε) α ℂ) (n K : ℕ) (eps : ℝ) (Ψ : Fin K × (Fin n → α) → ℂ) (m : ℕ)
    (W : Matrix (Fin K × Fin m) (Fin n → β) ℂ) : Prop :=
  IsUnitVec Ψ ∧ IsIsometry W ∧ 1 - eps ≤ egFidelity VN n K m Ψ W

/-- The code dimension `|R| = 2^{nQ}` of a rate-`Q` code on `n` channel uses, read as
`⌈2^{nQ}⌉` (the paper treats `2^{nQ}` as an integer). -/
noncomputable def codeDim (Q : ℝ) (n : ℕ) : ℕ :=
  ⌈(2 : ℝ) ^ ((n : ℝ) * Q)⌉₊

/-- There is a `(Q, n, ε)` entanglement generation code for the channel of `V_N` (pp. 2–3):
an encoding and a decoding channel with `dim R = ⌈2^{nQ}⌉` satisfying (1). -/
def HasEGCode {α β ε : Type} [Fintype α] [Fintype β] [Fintype ε] [DecidableEq β]
    (VN : Matrix (β × ε) α ℂ) (Q : ℝ) (n : ℕ) (eps : ℝ) : Prop :=
  ∃ (Ψ : Fin (codeDim Q n) × (Fin n → α) → ℂ) (m : ℕ)
    (W : Matrix (Fin (codeDim Q n) × Fin m) (Fin n → β) ℂ), IsEGCode VN n (codeDim Q n) eps Ψ m W

/-- `Q` is an achievable rate for entanglement generation over the channel of `V_N` (p. 3): there
are `ε_n → 0` and a `(Q, n, ε_n)` code for every `n ≥ 1`. -/
def IsAchievableRate {α β ε : Type} [Fintype α] [Fintype β] [Fintype ε] [DecidableEq β]
    (VN : Matrix (β × ε) α ℂ) (Q : ℝ) : Prop :=
  ∃ eps : ℕ → ℝ, Tendsto eps atTop (𝓝 0) ∧ ∀ n : ℕ, 1 ≤ n → HasEGCode VN Q n (eps n)

end HHWYDecoupling


