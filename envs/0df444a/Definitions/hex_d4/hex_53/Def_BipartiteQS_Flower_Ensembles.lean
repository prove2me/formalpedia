-- Prove2me | Definitions.hex_d4.hex_53.Def_BipartiteQS_Flower_Ensembles
-- name    : BipartiteQS_Flower_Ensembles
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:03:34.907727+00:00
-- url     : https://prove2.me/theorems/d453efe3-3241-5f70-ba51-0d065fb4b5b8
-- title:
--   Ensembles E₀, E₁, Holevo quantity χ(Λ(E_j)) and the channel mutual information I(τ; Λ) (§4.3.1)
-- statement:
--   Let $\{|i\rangle\}_{i\in G}$ be the computational basis of $\mathbb C^G$, $d=|G|$, $U$ a unitary and $\Lambda$ a CPTP map. With $E_0=\{\tfrac1d,|i\rangle\}$ and $E_1=\{\tfrac1d,U|i\rangle\}$, the Holevo quantities are $\chi(\Lambda(E_0))=S(\tfrac1d\sum_i\Lambda(|i\rangle\langle i|))-\tfrac1d\sum_iS(\Lambda(|i\rangle\langle i|))$ and likewise $\chi(\Lambda(E_1))$ with $U|i\rangle\langle i|U^\dagger$. With $\tau=\mathbb 1/d$ and $|\psi_d\rangle=d^{-1/2}\sum_i|i\rangle|i\rangle$, $I(\tau;\Lambda)=S(\tau)+S(\Lambda(\tau))-S((\mathbb 1\otimes\Lambda)(|\psi_d\rangle\langle\psi_d|))$. $S$ is the von Neumann entropy in bits; the general Holevo quantity of $\{p_x,\rho_x\}$ is $S(\sum_xp_x\rho_x)-\sum_xp_xS(\rho_x)$ (p. xx).
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, §4.3.1, p. 144

import Mathlib
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel

/-!
# The ensembles `E_0`, `E_1`, the Holevo quantity and `I(τ; Λ)` (Christandl 2006, §4.3.1, p. 144)

Christandl, *The Structure of Bipartite Quantum States* (PhD thesis, 2006),
arXiv:quant-ph/0604183v1, PDF page 171. Entropies are the published `QAlgorithms.vnEntropy`
(von Neumann entropy in bits; logarithms are base 2 throughout the thesis, p. xviii). CPTP maps
are the published `QAlgorithms.IsChannel` (a finite normalised Kraus family) on
`QAlgorithms.Superop ι κ` (maps `Matrix ι ι ℂ → Matrix κ κ ℂ`); `idTensorSuperop Λ` is
`𝟙 ⊗ Λ` with the reference as first factor.
-/

noncomputable section

open scoped Matrix

namespace BipartiteQS.Flower

open QAlgorithms

/-- The projector `|i⟩⟨i|` onto a computational basis vector. -/
def ketBra {G : Type} [DecidableEq G] (i : G) : Matrix G G ℂ := Matrix.single i i 1

/-- Holevo quantity of the ensemble `{p_x, ρ_x}` (p. xx, Theorem 0.4; p. 144):
`χ = S(Σ_x p_x ρ_x) − Σ_x p_x S(ρ_x)`, entropies in bits. -/
def holevoChi {X K : Type} [Fintype X] [Fintype K] [DecidableEq K]
    (p : X → ℝ) (ρ : X → Matrix K K ℂ) : ℝ :=
  vnEntropy (∑ x, (p x : ℂ) • ρ x) - ∑ x, p x * vnEntropy (ρ x)

/-- `χ(Λ(E_0))`, p. 144: the Holevo quantity of `Λ(E_0) = {1/d, Λ(|i⟩⟨i|)}`, `d = |G|`. -/
def chiE0 {G K : Type} [Fintype G] [DecidableEq G] [Fintype K] [DecidableEq K]
    (Λ : Superop G K) : ℝ :=
  holevoChi (fun _ : G => 1 / (Fintype.card G : ℝ)) (fun i => Λ (ketBra i))

/-- `χ(Λ(E_1))`, p. 144: the Holevo quantity of `Λ(E_1) = {1/d, Λ(U|i⟩⟨i|U†)}`. -/
def chiE1 {G K : Type} [Fintype G] [DecidableEq G] [Fintype K] [DecidableEq K]
    (U : Matrix G G ℂ) (Λ : Superop G K) : ℝ :=
  holevoChi (fun _ : G => 1 / (Fintype.card G : ℝ)) (fun i => Λ (U * ketBra i * Uᴴ))

/-- The maximally mixed state `τ = 𝟙/d`, p. 144. -/
def maxMixed (G : Type) [Fintype G] [DecidableEq G] : Matrix G G ℂ :=
  (1 / (Fintype.card G : ℂ)) • (1 : Matrix G G ℂ)

/-- `|ψ_d⟩⟨ψ_d|` for the maximally entangled `|ψ_d⟩ = d^{-1/2} Σ_i |i⟩|i⟩` purifying `τ`
(p. 144); the first factor is the reference. -/
def maxEntangled (G : Type) [Fintype G] [DecidableEq G] : Matrix (G × G) (G × G) ℂ :=
  fun p q => if p.1 = p.2 ∧ q.1 = q.2 then 1 / (Fintype.card G : ℂ) else 0

/-- The quantum mutual information of `Λ` relative to `τ`, p. 144:
`I(τ; Λ) = S(τ) + S(Λ(τ)) − S((𝟙 ⊗ Λ)(|ψ_d⟩⟨ψ_d|))`. -/
def channelMutualInfo {G K : Type} [Fintype G] [DecidableEq G] [Fintype K] [DecidableEq K]
    (Λ : Superop G K) : ℝ :=
  vnEntropy (maxMixed G) + vnEntropy (Λ (maxMixed G)) -
    vnEntropy (idTensorSuperop Λ (maxEntangled G))

end BipartiteQS.Flower


