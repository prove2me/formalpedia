-- Prove2me | Definitions.hex_90.hex_38.Def_HighOrderDD_SystemBath
-- name    : HighOrderDD_SystemBath
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:21:37.941707+00:00
-- url     : https://prove2.me/theorems/9038d8fc-2343-5164-8528-08f47ed1f15d
-- title:
--   System-bath operators $\sigma\otimes B$, the interaction $H_{SB}=\sum_\alpha\sigma_\alpha\otimes B_\alpha$, the twirl $\Pi_G$ and decoupling groups (Eq. (9))
-- statement:
--   The system is $n$ qubits and the bath $\mathcal H_B$ is an arbitrary complex normed space (a Hilbert space, possibly infinite-dimensional, in the theorems).
--
--   - An operator on $\mathbb C^{2^n}\otimes\mathcal H_B$ is a $2^n\times2^n$ block matrix whose blocks are bounded operators on $\mathcal H_B$; $\sigma\otimes B$ has blocks $\sigma_{ij}B$, and $g\otimes I_B$ has blocks $g_{ij}I_B$.
--   - **Interaction**: $H_{SB}=\sum_{\alpha\ne I}\sigma_\alpha\otimes B_\alpha$, summed over the non-identity $n$-qubit Pauli strings $\sigma_\alpha$; the string $\sigma_\alpha$ **appears** in $H_{SB}$ when $\sigma_\alpha\ne I$ and $B_\alpha\neq0$.
--   - **Twirl**: $\Pi_G(X)=\frac1{|G|}\sum_{g\in G}(g^\dagger\otimes I_B)X(g\otimes I_B)$.
--   - **Decoupling group** (Eq. (9)): $G$ is a finite subgroup of the $n$-qubit Pauli group $\mathcal P_n=\{i^k\sigma\}$ such that $[H_0,g\otimes I_B]=0$ for every $g\in G$ and $\Pi_G(H_{SB})=0$.
--
--   **Formalization Note** Pauli strings and $\mathcal P_n$ are the published `QThermalClassical.pauliOp` and `QThermalClassical.Supplement.pauliGroup` (qubits `Fin n`). $G$ is a subgroup of the group of invertible $2^n\times2^n$ complex matrices all of whose elements lie in $\mathcal P_n$; it is finite (stated explicitly, as in the paper; it also follows from $\mathcal P_n$ being finite). The twirl's sum over $G$ is a finite sum. The block-matrix encoding of $\mathbb C^{2^n}\otimes\mathcal H_B$ is the algebraic tensor product $M_{2^n}(\mathbb C)\otimes B(\mathcal H_B)\cong M_{2^n}(B(\mathcal H_B))$.
-- source:
--   Kim and Marvian, arXiv:2602.05343v2, Eqs. (1)-(4) and (9), p. 3

import Mathlib
import Definitions.hex_fd.hex_8e.Def_QThermalClassical_Supplement_STAB

set_option autoImplicit false

/-!
System-bath operators, the system-bath interaction `H_SB = Σ_α σ_α ⊗ B_α`, the group twirl
`Π_G` and decoupling groups (L. Kim and M. Marvian, *High-order dynamical decoupling in the
weak-coupling regime*, arXiv:2602.05343v2, Eqs. (1)-(4) and (9), p. 3).

The system is `n` qubits, `ℂ^{2^n} = (Fin n → Bool) → ℂ`, with the published Pauli strings
`QThermalClassical.pauliOp` and Pauli group `QThermalClassical.Supplement.pauliGroup`. The bath is
an arbitrary complex normed space `HB` (a Hilbert space in the theorems, possibly
infinite-dimensional). An operator on `ℂ^{2^n} ⊗ HB` is encoded as a `2^n × 2^n` block matrix with
entries bounded operators on the bath: `(σ ⊗ B)_{ij} = σ_{ij} B`.
-/

noncomputable section

open Matrix QThermalClassical QThermalClassical.Supplement

namespace HighOrderDD

/-- Bounded operators on `ℂ^{2^n} ⊗ H_B`, as block matrices indexed by computational-basis
strings of the `n` qubits with entries bounded operators on the bath `H_B`. -/
abbrev SBOp (n : ℕ) (HB : Type*) [NormedAddCommGroup HB] [NormedSpace ℂ HB] :=
  Matrix (Fin n → Bool) (Fin n → Bool) (HB →L[ℂ] HB)

/-- The tensor product `σ ⊗ B` of a system operator and a bath operator: the block matrix with
blocks `σ_{ij} • B`. -/
def tensorSB {n : ℕ} {HB : Type*} [NormedAddCommGroup HB] [NormedSpace ℂ HB]
    (σ : Op (Fin n)) (B : HB →L[ℂ] HB) : SBOp n HB :=
  Matrix.of fun i j => σ i j • B

/-- A system operator acting trivially on the bath, `g ⊗ I_B`. -/
def sysOp {n : ℕ} {HB : Type*} [NormedAddCommGroup HB] [NormedSpace ℂ HB]
    (g : Op (Fin n)) : SBOp n HB :=
  tensorSB g 1

/-- The system-bath interaction `H_SB = Σ_α σ_α ⊗ B_α`, the sum over the non-identity `n`-qubit
Pauli strings `σ_α` (arXiv:2602.05343v2, p. 3, before Eq. (4)); `B α` is the bath operator of the
string `α` (its value at the identity string is not used). -/
def interaction {n : ℕ} {HB : Type*} [NormedAddCommGroup HB] [NormedSpace ℂ HB]
    (B : PauliWord (Fin n) → (HB →L[ℂ] HB)) : SBOp n HB :=
  ∑ s ∈ Finset.univ.filter (fun s : PauliWord (Fin n) => s ≠ 0), tensorSB (pauliOp s) (B s)

/-- The Pauli string `σ_α` appears in `H_SB = Σ_α σ_α ⊗ B_α`: it is not the identity string and
its bath operator is nonzero. -/
def Appears {n : ℕ} {HB : Type*} [NormedAddCommGroup HB] [NormedSpace ℂ HB]
    (B : PauliWord (Fin n) → (HB →L[ℂ] HB)) (s : PauliWord (Fin n)) : Prop :=
  s ≠ 0 ∧ B s ≠ 0

/-- The group twirl `Π_G(X) = (1/|G|) Σ_{g ∈ G} (g† ⊗ I_B) X (g ⊗ I_B)` over a finite group `G` of
invertible `n`-qubit operators (arXiv:2602.05343v2, after Eq. (9), p. 3). -/
def twirl {n : ℕ} {HB : Type*} [NormedAddCommGroup HB] [NormedSpace ℂ HB]
    (G : Subgroup (Op (Fin n))ˣ) (X : SBOp n HB) : SBOp n HB :=
  ((Nat.card G : ℂ)⁻¹) • ∑ᶠ g : G,
    sysOp ((g : (Op (Fin n))ˣ) : Op (Fin n))ᴴ * X * sysOp ((g : (Op (Fin n))ˣ) : Op (Fin n))

/-- `G` is a **decoupling group** for `H_0` and `H_SB` (arXiv:2602.05343v2, Eq. (9), p. 3): a
finite subgroup of the `n`-qubit Pauli group `P_n` (as a subgroup of the invertible
`2^n × 2^n` matrices) every element of which commutes with `H_0`, `[H_0, g ⊗ I_B] = 0`, and whose
twirl of `H_SB` vanishes, `Π_G(H_SB) = 0`. -/
def IsDecouplingGroup {n : ℕ} {HB : Type*} [NormedAddCommGroup HB] [NormedSpace ℂ HB]
    (H0 HSB : SBOp n HB) (G : Subgroup (Op (Fin n))ˣ) : Prop :=
  Finite G ∧
    (∀ g ∈ G, ((g : (Op (Fin n))ˣ) : Op (Fin n)) ∈ pauliGroup (Fin n)) ∧
    (∀ g ∈ G, H0 * sysOp ((g : (Op (Fin n))ˣ) : Op (Fin n)) =
      sysOp ((g : (Op (Fin n))ˣ) : Op (Fin n)) * H0) ∧
    twirl G HSB = 0

end HighOrderDD


