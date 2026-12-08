-- Prove2me | Definitions.hex_01.hex_96.Def_QCTradeoff_Ensemble
-- name    : QCTradeoff_Ensemble
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:19:53.304308+00:00
-- url     : https://prove2.me/theorems/01962870-2d01-5ab5-99b2-7e7a05179e47
-- title:
--   Pure-state ensembles, blocks $E^{\otimes n}$, fidelity with a pure state, Holevo $\chi$, and $S(A:C)$, $S(A:B|C)$ of a classical-quantum encoding
-- statement:
--   An **ensemble** $E=\{|\phi_i\rangle,p_i\}_{i\in\iota}$ on $\mathbb C^H$ ($H$ a finite set, $d=|H|$) is a family of vectors $\psi_i\in\mathbb C^H$ and weights $p_i$; it is **valid** when every $\psi_i$ is a unit vector and $p$ is a probability vector. Labels may repeat states. Its average state is $\sum_i p_i|\phi_i\rangle\langle\phi_i|$ and $S(E)$ is the von Neumann entropy of the average state, with $\log$ base 2 (p. 6).
--
--   The **block ensemble** $E^{\otimes n}=\{\phi_I,p_I\}$ has labels $I=i_1\dots i_n\in\iota^n$, vectors $|\phi_I\rangle=|\phi_{i_1}\rangle\otimes\cdots\otimes|\phi_{i_n}\rangle$ on $(\mathbb C^H)^{\otimes n}=\mathbb C^{H^n}$ and weights $p_I=p_{i_1}\cdots p_{i_n}$ (Eqs. (3)-(5)). The tensor product $E_1\otimes E_2$ has labels $(i_1,i_2)$, vectors $|\phi_{i_1}\rangle\otimes|\phi_{i_2}\rangle$ and weights $p_{i_1}p_{i_2}$.
--
--   The (squared) **fidelity** of a state $\rho$ with a pure state $|v\rangle$ is $F(\rho,|v\rangle\langle v|)=\langle v|\rho|v\rangle$ (Eq. (7), the pure case of Eq. (6)). A **density matrix** is positive semidefinite with trace 1. The **Holevo quantity** of $\{\rho_l,p_l\}$ is $\chi=S(\sum_l p_l\rho_l)-\sum_l p_lS(\rho_l)$ (Eq. (22)). The classical mutual information of a joint law $P(x,y)$ is $H(X:Y)=H(X)+H(Y)-H(X,Y)$ (bits).
--
--   A **classical-quantum encoding** of labels $l$ into registers $B$, $C$ is $l\mapsto\sum_jp(j|l)\,\omega_{l,j}\otimes|j\rangle\langle j|$ (Eq. (9)); it is valid when $p(\cdot|l)$ is a probability vector and every $\omega_{l,j}$ a density matrix. For the state $\rho^{ABC}=\sum_l p_l|l\rangle\langle l|\otimes p(j|l)\omega_{l,j}\otimes|j\rangle\langle j|$ (Eq. (17)):
--   - $S(A:C)$ is the classical mutual information $H(l:j)$ of $p_lp(j|l)$ (p. 10);
--   - $S(A:B|C)=\sum_jq_j\chi(E_j)=\sum_j q_jS\big(\sum_l q(l|j)\omega_{l,j}\big)-\sum_{l,j}p_lp(j|l)S(\omega_{l,j})$ with $q_j=\sum_lp_lp(j|l)$, $q(l|j)=p_lp(j|l)/q_j$ (Eq. (21)); a $j$ with $q_j=0$ contributes 0.
--
--   **Formalization Note** Logarithms are base 2 (published `vnEntropy` and `shannonBits`, both in bits). $S(A:C)$ and $S(A:B|C)$ are defined by the paper's own cq-state expressions ($H(I:j)$, p. 10, and Eq. (21)), which equal Eqs. (18)-(19) on the state (17). The fidelity is stated only with a pure second argument, which is every use in the paper (Eqs. (8), (24), (56), (102), (114), (132)). $\mathbb C^d$ is $\mathbb C^H$ for a finite type $H$ with $|H|=d$.
-- source:
--   P. Hayden, R. Jozsa, A. Winter, Trading quantum for classical resources in quantum data compression, arXiv:quant-ph/0204038v1, Section 2, pp. 6-7, Eqs. (3)-(9); Section 3.1, p. 10, Eqs. (17)-(22); Proposition 5.1, p. 27

import Mathlib
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_13.hex_10.Def_BBPSSW_Distill_shannonBits

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

/-!
Pure-state ensembles, their `n`-fold blocks, the squared fidelity with a pure state, the Holevo
quantity, classical mutual information and the information quantities `S(A : C)`, `S(A : B|C)` of a
classical-quantum encoding (Hayden, Jozsa, Winter, *Trading quantum for classical resources in
quantum data compression*, arXiv:quant-ph/0204038v1, Section 2, pp. 6-8, Eqs. (3)-(9); Section 3.1,
p. 10, Eqs. (17)-(22)).

Logarithms are base 2 throughout (p. 6): the von Neumann entropy is the published
`ShadowTomography.QuantumLB.vnEntropy` (bits) and the Shannon entropy the published
`BBPSSW.Distill.shannonBits` (bits).
-/

namespace QCTradeoff

/-- A **(pure-state) ensemble** `E = {|ϕ_i⟩, p_i}_{i ∈ ι}` on the Hilbert space `ℂ^H` (p. 6): a vector
`ψ i : H → ℂ` and a weight `p i` for every label `i`. Validity (unit vectors, `p` a probability
vector) is the separate predicate `Ensemble.IsValid`. Labels may repeat states. -/
structure Ensemble (ι H : Type) where
  /-- The state vector `|ϕ_i⟩` of label `i`. -/
  ψ : ι → H → ℂ
  /-- The prior probability `p_i` of label `i`. -/
  p : ι → ℝ

/-- `v` is a unit vector: `∑ₕ |v h|² = 1`. -/
def IsUnitVec {H : Type} [Fintype H] (v : H → ℂ) : Prop :=
  ∑ h, Complex.normSq (v h) = 1

/-- `q` is a probability vector on the finite set `α`. -/
def IsProbVec {α : Type} [Fintype α] (q : α → ℝ) : Prop :=
  (∀ a, 0 ≤ q a) ∧ ∑ a, q a = 1

/-- A classical channel (stochastic matrix) `p(j|i)` from `α` to `β`: every row is a probability
vector. -/
def IsStochastic {α β : Type} [Fintype β] (ch : α → β → ℝ) : Prop :=
  ∀ a, IsProbVec (ch a)

/-- The ensemble is valid: every `ψ i` is a unit vector and `p` is a probability vector. -/
def Ensemble.IsValid {ι H : Type} [Fintype ι] [Fintype H] (E : Ensemble ι H) : Prop :=
  (∀ i, IsUnitVec (E.ψ i)) ∧ IsProbVec E.p

/-- The pure state `|v⟩⟨v|` as a matrix. -/
def proj {H : Type} (v : H → ℂ) : Matrix H H ℂ :=
  fun a b => v a * star (v b)

/-- A density matrix: positive semidefinite with unit trace. -/
def IsDensity {K : Type} [Fintype K] (ρ : Matrix K K ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The squared fidelity `F(ρ, |v⟩⟨v|) = ⟨v|ρ|v⟩` of a state `ρ` with the pure state `|v⟩`
(Eqs. (6)-(7): for a pure second argument the fidelity of Eq. (6) is `⟨ω|ρ|ω⟩ = Tr(ρω)`). -/
noncomputable def fid {K : Type} [Fintype K] (v : K → ℂ) (ρ : Matrix K K ℂ) : ℝ :=
  (dotProduct (star v) (ρ.mulVec v)).re

/-- The average state `∑ᵢ pᵢ |ϕᵢ⟩⟨ϕᵢ|` of the ensemble. -/
noncomputable def Ensemble.avg {ι H : Type} [Fintype ι] (E : Ensemble ι H) : Matrix H H ℂ :=
  ∑ i, (E.p i : ℂ) • proj (E.ψ i)

/-- `S(E) = S(∑ᵢ pᵢ ϕᵢ)`, the von Neumann entropy (bits) of the average state (p. 6). -/
noncomputable def Ensemble.entropy {ι H : Type} [Fintype ι] [Fintype H] [DecidableEq H]
    (E : Ensemble ι H) : ℝ :=
  ShadowTomography.QuantumLB.vnEntropy E.avg

/-- The block vector `|ϕ_I⟩ = |ϕ_{i₁}⟩ ⊗ ⋯ ⊗ |ϕ_{iₙ}⟩` on `(ℂ^H)^{⊗n} = ℂ^{Fin n → H}` (Eq. (4)). -/
def blockVec {ι H : Type} {n : ℕ} (ψ : ι → H → ℂ) (I : Fin n → ι) : (Fin n → H) → ℂ :=
  fun x => ∏ k, ψ (I k) (x k)

/-- The product weight `p_I = p_{i₁} ⋯ p_{iₙ}` (Eq. (5)). -/
def blockProb {ι : Type} {n : ℕ} (p : ι → ℝ) (I : Fin n → ι) : ℝ :=
  ∏ k, p (I k)

/-- The i.i.d. block ensemble `E^{⊗n} = {ϕ_I, p_I}` with labels `I ∈ ιⁿ` on `(ℂ^H)^{⊗n}`
(Eqs. (3)-(5)). -/
def Ensemble.pow {ι H : Type} (E : Ensemble ι H) (n : ℕ) : Ensemble (Fin n → ι) (Fin n → H) :=
  ⟨blockVec E.ψ, blockProb E.p⟩

/-- The tensor product `E₁ ⊗ E₂ = {|ϕ_{i₁}⟩ ⊗ |ϕ_{i₂}⟩, p_{i₁} p_{i₂}}` of two ensembles, on
`ℂ^{H₁} ⊗ ℂ^{H₂} = ℂ^{H₁ × H₂}` (Proposition 5.1). -/
def Ensemble.tensor {ι₁ ι₂ H₁ H₂ : Type} (E₁ : Ensemble ι₁ H₁) (E₂ : Ensemble ι₂ H₂) :
    Ensemble (ι₁ × ι₂) (H₁ × H₂) :=
  ⟨fun i x => E₁.ψ i.1 x.1 * E₂.ψ i.2 x.2, fun i => E₁.p i.1 * E₂.p i.2⟩

/-- The Holevo quantity `χ({ρ_l, p_l}) = S(∑ p_l ρ_l) − ∑ p_l S(ρ_l)` (Eq. (22)), in bits. -/
noncomputable def holevo {L K : Type} [Fintype L] [Fintype K] [DecidableEq K]
    (ρ : L → Matrix K K ℂ) (p : L → ℝ) : ℝ :=
  ShadowTomography.QuantumLB.vnEntropy (∑ l, (p l : ℂ) • ρ l) -
    ∑ l, p l * ShadowTomography.QuantumLB.vnEntropy (ρ l)

/-- The classical mutual information `H(X : Y) = H(X) + H(Y) − H(X, Y)` (bits) of a joint
distribution `P(x, y)` on a finite product. -/
noncomputable def mutualInfo {α β : Type} [Fintype α] [Fintype β] (P : α → β → ℝ) : ℝ :=
  BBPSSW.Distill.shannonBits (fun a => ∑ b, P a b) +
    BBPSSW.Distill.shannonBits (fun b => ∑ a, P a b) -
    BBPSSW.Distill.shannonBits (fun ab : α × β => P ab.1 ab.2)

/-- A **classical-quantum encoding** of the labels `L` into a quantum register `B` and a classical
register `C` (Eq. (9)): label `l` is mapped to `∑_j p(j|l) ω_{l,j} ⊗ |j⟩⟨j|`. Validity (stochastic
`p(·|·)`, density matrices `ω`) is `CQEncoder.IsValid`. -/
structure CQEncoder (L B C : Type) where
  /-- The conditional distribution `p(j|l)` of the classical output. -/
  ch : L → C → ℝ
  /-- The quantum output `ω_{l,j}` on `B` given label `l` and classical output `j`. -/
  ω : L → C → Matrix B B ℂ

/-- The encoding is valid: `p(·|l)` is a probability vector and every `ω_{l,j}` a density matrix. -/
def CQEncoder.IsValid {L B C : Type} [Fintype B] [Fintype C] (e : CQEncoder L B C) : Prop :=
  IsStochastic e.ch ∧ ∀ l j, IsDensity (e.ω l j)

/-- The encoded state `E(l) = ∑_j p(j|l) ω_{l,j} ⊗ |j⟩⟨j|^C` on `B ⊗ C` (Eq. (9)). -/
noncomputable def CQEncoder.state {L B C : Type} [DecidableEq C] (e : CQEncoder L B C) (l : L) :
    Matrix (B × C) (B × C) ℂ :=
  fun x y => if x.2 = y.2 then (e.ch l x.2 : ℂ) * e.ω l x.2 x.1 y.1 else 0

/-- `S(A : C)` of the state `ρ^{ABC} = ∑ p_l |l⟩⟨l| ⊗ p(j|l) ω_{l,j} ⊗ |j⟩⟨j|` (Eqs. (17)-(18)): the
classical mutual information `H(l : j)` of the joint distribution `p_l p(j|l)` (p. 10). -/
noncomputable def infoAC {L C : Type} [Fintype L] [Fintype C] (p : L → ℝ) (ch : L → C → ℝ) : ℝ :=
  mutualInfo (fun l j => p l * ch l j)

/-- `S(A : B|C)` of `ρ^{ABC}` (Eqs. (17), (19)) in the form of Eq. (21): the average Holevo
quantity `∑_j q_j χ(E_j)` of the conditional ensembles `E_j = {ω_{l,j}, q(l|j)}`, with
`q_j = ∑_l p_l p(j|l)` and `q(l|j) = p_l p(j|l)/q_j`. Written as
`∑_j q_j S(∑_l q(l|j) ω_{l,j}) − ∑_{l,j} p_l p(j|l) S(ω_{l,j})`; a `j` with `q_j = 0` contributes 0. -/
noncomputable def condMI {L B C : Type} [Fintype L] [Fintype B] [DecidableEq B] [Fintype C]
    (p : L → ℝ) (ch : L → C → ℝ) (ω : L → C → Matrix B B ℂ) : ℝ :=
  ∑ j, ((∑ l, p l * ch l j) *
      ShadowTomography.QuantumLB.vnEntropy
        (∑ l, ((p l * ch l j / ∑ l', p l' * ch l' j : ℝ) : ℂ) • ω l j)) -
    ∑ l, ∑ j, p l * ch l j * ShadowTomography.QuantumLB.vnEntropy (ω l j)

end QCTradeoff


