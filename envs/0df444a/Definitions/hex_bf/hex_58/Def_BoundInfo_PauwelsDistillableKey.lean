-- Prove2me | Definitions.hex_bf.hex_58.Def_BoundInfo_PauwelsDistillableKey
-- name    : BoundInfo_PauwelsDistillableKey
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T04:21:09.380849+00:00
-- url     : https://prove2.me/theorems/bf582f8b-2efd-507b-bfcb-ec08df11a934
-- title:
--   The two-way distillable key $K_D^{\leftrightarrow}(\sigma)$ (key distillation by local operations and public communication against a purifying Eve)
-- statement:
--   $K_D^{\leftrightarrow}(\sigma)$ is "the rate of secret key distillable from many copies of $\sigma$ by local operations and two-way public communication, with Eve holding a purifying system" (p. 20; Horodecki et al. [36, 37]).
--
--   For a pure state $\psi_{ABE}$ and $n$ copies: Alice holds $A^n$ and an ancilla in $|0\rangle$, Bob $B^n$ and an ancilla, Eve $E^n$. In each public round (Alice in even rounds, Bob in odd ones) the speaker applies a quantum instrument to her or his registers (Kraus operators $K_{m,j}$ with $\sum_{m,j}K_{m,j}^\dagger K_{m,j}=1$, chosen by the transcript so far) and broadcasts the outcome $m$. At the end Alice and Bob measure key POVMs (outcomes in $\{1,\dots,K\}$, chosen by the transcript). The **security error** is $\big\|\rho_{K_AK_BE^nC}-\frac1K\sum_k|kk\rangle\langle kk|\otimes\rho_{E^nC}\big\|_1$. A sequence of protocols with security error $\to0$ distils key at rate $\liminf\frac1n\log_2K_n$; the pure-state distillable key is the supremum of these rates. $K_D^{\leftrightarrow}(\sigma)$ is its infimum over all purifications $\psi$ of $\sigma$ (any purifying dimension).
--
--   **Formalization Note** All purifications differ by an isometry on Eve's system, so the infimum equals the value at any one of them (the paper uses the canonical purification (I.48)). Kraus representations give every finite-dimensional instrument; local registers of fixed size with ancillas include every LOPC protocol up to embedding. The trace norm is the sum of singular values; the cq states are block diagonal in the classical labels, so the norm is the sum of the blockwise norms. Valued in `EReal`.
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Corollary 3, p. 4; Eq. (I.47), p. 20; Refs. [36, 37]

import Mathlib
import Definitions.hex_bb.hex_53.Def_BoundInfo_PauwelsSecretKeyRate

set_option autoImplicit false

open Classical Matrix Filter Topology ComplexOrder

noncomputable section

/-!
The two-way distillable key `K_D^↔(σ)` of a bipartite state (Pauwels, Gisin, Renner,
arXiv:2607.25838v2, Corollary 3, p. 4, and (I.47), p. 20: "the rate of secret key distillable
from many copies of σ_α by local operations and two-way public communication, with Eve holding a
purifying system"; Horodecki, Horodecki, Horodecki, Oppenheim, Refs. [36, 37]).

Alice holds `Aⁿ` and a local ancilla, Bob `Bⁿ` and an ancilla, Eve the purifying system `Eⁿ`.
In each public round the speaker applies a quantum instrument (given by Kraus operators) to her or
his own registers, chosen as a function of the transcript so far, and broadcasts the outcome; at
the end Alice and Bob measure key POVMs chosen as functions of the transcript. The protocol is
`ε`-secure when the final classical-quantum state of `(K_A, K_B, Eⁿ, transcript)` is `ε`-close in
trace norm to the ideal state `(1/K) ∑ₖ |kk⟩⟨kk| ⊗ ρ_{Eⁿ, transcript}`.
-/

namespace BoundInfo

/-- The trace norm `‖X‖₁ = Tr √(X†X)` (sum of singular values). -/
def traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) : ℝ :=
  ∑ i, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues i)

/-- `ψ` is a purification of the bipartite operator `σ`: `σ = Tr_E |ψ⟩⟨ψ|`. -/
def IsPurification {A B E : Type*} [Fintype E] (σ : Matrix (A × B) (A × B) ℂ)
    (ψ : A × B × E → ℂ) : Prop :=
  ∀ x y : A × B, σ x y = ∑ e, ψ (x.1, x.2, e) * star (ψ (y.1, y.2, e))

/-- The `n`-copy vector `ψ^{⊗n}` on `Aⁿ × Bⁿ × Eⁿ`. -/
def nCopyVec {A B E : Type*} (ψ : A × B × E → ℂ) (n : ℕ) :
    (Fin n → A) × (Fin n → B) × (Fin n → E) → ℂ :=
  fun v => ∏ i, ψ (v.1 i, v.2.1 i, v.2.2 i)

/-- A key-distillation protocol by local operations and public communication (LOPC) on `n`
copies: Alice's register is `Aⁿ` with an ancilla `Fin (a + 1)` (initially `|0⟩`), Bob's is `Bⁿ`
with an ancilla `Fin (b + 1)`. Round `i < rounds` is Alice's if `i` is even and Bob's if odd: the
speaker applies the instrument with Kraus operators `kraus i h m j` (`m ∈ Fin M` the broadcast
outcome, `j ∈ Fin c` the Kraus index), chosen by the transcript `h` so far. At the end Alice and
Bob measure the key POVMs `povmA t`, `povmB t` (outcomes `Fin K`) chosen by the full transcript
`t`. -/
structure LOPCProtocol (A B : Type*) (n : ℕ) where
  a : ℕ
  b : ℕ
  rounds : ℕ
  M : ℕ
  c : ℕ
  K : ℕ
  krausA : ℕ → List (Fin M) → Fin M → Fin c →
    Matrix ((Fin n → A) × Fin (a + 1)) ((Fin n → A) × Fin (a + 1)) ℂ
  krausB : ℕ → List (Fin M) → Fin M → Fin c →
    Matrix ((Fin n → B) × Fin (b + 1)) ((Fin n → B) × Fin (b + 1)) ℂ
  povmA : (Fin rounds → Fin M) → Fin K →
    Matrix ((Fin n → A) × Fin (a + 1)) ((Fin n → A) × Fin (a + 1)) ℂ
  povmB : (Fin rounds → Fin M) → Fin K →
    Matrix ((Fin n → B) × Fin (b + 1)) ((Fin n → B) × Fin (b + 1)) ℂ

namespace LOPCProtocol

variable {A B E : Type*} [Fintype A] [Fintype B] [Fintype E] {n : ℕ}

/-- Validity: every instrument is trace preserving (`∑_{m,j} K†K = 1`), the key measurements
are POVMs, and the key set is nonempty. -/
def IsValid (π : LOPCProtocol A B n) : Prop :=
  (∀ i h, ∑ m, ∑ j, (π.krausA i h m j)ᴴ * π.krausA i h m j = 1) ∧
  (∀ i h, ∑ m, ∑ j, (π.krausB i h m j)ᴴ * π.krausB i h m j = 1) ∧
  (∀ t k, (π.povmA t k).PosSemidef) ∧ (∀ t, ∑ k, π.povmA t k = 1) ∧
  (∀ t k, (π.povmB t k).PosSemidef) ∧ (∀ t, ∑ k, π.povmB t k = 1) ∧
  0 < π.K

/-- The global register: Alice's, Bob's and Eve's (`Eⁿ`). -/
abbrev Global (π : LOPCProtocol A B n) (E : Type*) :=
  ((Fin n → A) × Fin (π.a + 1)) × ((Fin n → B) × Fin (π.b + 1)) × (Fin n → E)

/-- An operator on Alice's register, acting as `X ⊗ 1_B ⊗ 1_E` on the global register. -/
def liftA (π : LOPCProtocol A B n) (E : Type*) [Fintype E]
    (X : Matrix ((Fin n → A) × Fin (π.a + 1)) ((Fin n → A) × Fin (π.a + 1)) ℂ) :
    Matrix (π.Global E) (π.Global E) ℂ :=
  fun u v => X u.1 v.1 * (if u.2 = v.2 then 1 else 0)

/-- An operator on Bob's register, acting as `1_A ⊗ X ⊗ 1_E` on the global register. -/
def liftB (π : LOPCProtocol A B n) (E : Type*) [Fintype E]
    (X : Matrix ((Fin n → B) × Fin (π.b + 1)) ((Fin n → B) × Fin (π.b + 1)) ℂ) :
    Matrix (π.Global E) (π.Global E) ℂ :=
  fun u v => X u.2.1 v.2.1 * (if u.1 = v.1 ∧ u.2.2 = v.2.2 then 1 else 0)

/-- The initial global vector `ψ^{⊗n} ⊗ |0⟩_{A'} ⊗ |0⟩_{B'}`. -/
def initVec (π : LOPCProtocol A B n) (ψ : A × B × E → ℂ) : π.Global E → ℂ :=
  fun u => if u.1.2 = 0 ∧ u.2.1.2 = 0 then nCopyVec ψ n (u.1.1, u.2.1.1, u.2.2) else 0

/-- The Kraus operator of round `i` (outcome `t i`, Kraus index `j`) on the global register. -/
def roundOp (π : LOPCProtocol A B n) (E : Type*) [Fintype E] (i : ℕ) (hi : i < π.rounds)
    (t : Fin π.rounds → Fin π.M) (j : Fin π.c) : Matrix (π.Global E) (π.Global E) ℂ :=
  if Even i then π.liftA E (π.krausA i (transcriptPrefix t i) (t ⟨i, hi⟩) j)
  else π.liftB E (π.krausB i (transcriptPrefix t i) (t ⟨i, hi⟩) j)

/-- The unnormalized global state after the first `i` rounds, on the branch whose outcomes are
the first `i` entries of `t`. -/
def stateAfter (π : LOPCProtocol A B n) (ψ : A × B × E → ℂ) :
    ℕ → (Fin π.rounds → Fin π.M) → Matrix (π.Global E) (π.Global E) ℂ
  | 0, _ => vecMulVec (π.initVec ψ) (star (π.initVec ψ))
  | i + 1, t =>
    if hi : i < π.rounds then
      ∑ j, π.roundOp E i hi t j * π.stateAfter ψ i t * (π.roundOp E i hi t j)ᴴ
    else π.stateAfter ψ i t

/-- Eve's unnormalized state on the branch with transcript `t` and keys `(k_A, k_B)`:
`Tr_{AB}[(P^t_{k_A} ⊗ Q^t_{k_B} ⊗ 1_E) ρ_t]`. -/
def eveBlock (π : LOPCProtocol A B n) (ψ : A × B × E → ℂ) (t : Fin π.rounds → Fin π.M)
    (ka kb : Fin π.K) : Matrix (Fin n → E) (Fin n → E) ℂ :=
  fun e e' => ∑ al, ∑ bl,
    (π.liftA E (π.povmA t ka) * π.liftB E (π.povmB t kb) * π.stateAfter ψ π.rounds t)
      (al, bl, e) (al, bl, e')

/-- Eve's unnormalized state on the branch with transcript `t`. -/
def eveMarginal (π : LOPCProtocol A B n) (ψ : A × B × E → ℂ) (t : Fin π.rounds → Fin π.M) :
    Matrix (Fin n → E) (Fin n → E) ℂ :=
  ∑ ka, ∑ kb, π.eveBlock ψ t ka kb

/-- The security error: the trace distance (`‖·‖₁`, block-diagonal in the classical registers)
between the final state of `(K_A, K_B, Eⁿ, transcript)` and the ideal
`(1/K) ∑ₖ |kk⟩⟨kk| ⊗ ρ_{Eⁿ, transcript}`. -/
def securityError (π : LOPCProtocol A B n) (ψ : A × B × E → ℂ) : ℝ :=
  ∑ t, ∑ ka, ∑ kb, traceNorm (π.eveBlock ψ t ka kb -
    (if ka = kb then (1 / (π.K : ℂ)) else 0) • π.eveMarginal ψ t)

end LOPCProtocol

/-- A sequence of LOPC protocols, one per number of copies, distils a secret key from the pure
state `ψ_{ABE}` (Eve holding `E`): every protocol is valid and the security error tends to `0`. -/
def IsKeyDistillationSeq {A B E : Type*} [Fintype A] [Fintype B] [Fintype E]
    (ψ : A × B × E → ℂ) (π : (n : ℕ) → LOPCProtocol A B n) : Prop :=
  (∀ n, (π n).IsValid) ∧ Tendsto (fun n => (π n).securityError ψ) atTop (𝓝 0)

/-- The distillable-key rate against Eve holding `E` of a pure tripartite state `ψ_{ABE}`: the
supremum of `liminf (1/n) log₂ K_n` over key-distillation sequences. -/
def pureDistillableKey {A B E : Type*} [Fintype A] [Fintype B] [Fintype E]
    (ψ : A × B × E → ℂ) : EReal :=
  ⨆ (π : (n : ℕ) → LOPCProtocol A B n) (_ : IsKeyDistillationSeq ψ π),
    liminf (fun n : ℕ => ((Real.logb 2 ((π n).K : ℝ) / (n : ℝ) : ℝ) : EReal)) atTop

/-- The two-way distillable key `K_D^↔(σ)` of a bipartite state `σ`, with Eve holding a purifying
system: the infimum of `pureDistillableKey ψ` over all purifications `ψ` of `σ` with a purifying
register `Fin e` of any dimension (all purifications give the same value, since they differ by
an isometry on Eve's system; the infimum is Eve's best choice). -/
def twoWayDistillableKey {A B : Type*} [Fintype A] [Fintype B]
    (σ : Matrix (A × B) (A × B) ℂ) : EReal :=
  ⨅ (e : ℕ) (ψ : A × B × Fin e → ℂ) (_ : IsPurification σ ψ), pureDistillableKey ψ

end BoundInfo


