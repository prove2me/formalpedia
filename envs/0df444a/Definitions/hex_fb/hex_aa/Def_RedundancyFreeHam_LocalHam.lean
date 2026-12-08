-- Prove2me | Definitions.hex_fb.hex_aa.Def_RedundancyFreeHam_LocalHam
-- name    : RedundancyFreeHam_LocalHam
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:23:55.143483+00:00
-- url     : https://prove2.me/theorems/fbaa4fb6-244d-5ade-a41e-2f5ba78cf2ce
-- title:
--   The local Hamiltonian problem for redundancy-free Pauli Hamiltonians (locality 5, coefficients 1, degree 26)
-- statement:
--   An instance consists of a number of qubits $n$, a list of terms $(c_j,P_j)$ with rational coefficients and Pauli strings $P_j$ on $n$ qubits, and thresholds $a<b$. The promise is that every $P_j$ acts on at most five qubits, $|c_j|\le1$, the family $(P_j)$ is Pauli redundancy-free, every $P_j$ anticommutes with at most 26 others, and
--
--   $$b-a\ge(n+1)^{-c}$$
--
--   for the gap exponent $c$. With $H=\sum_jc_jP_j$, the instance is a YES instance if $\lambda_{\min}(H)\le a$ and a NO instance if $\lambda_{\min}(H)\ge b$.
--
--   **Formalization Note** $n$ is written in unary and each Pauli string sparsely, as a list of (qubit, letter) pairs; $\lambda_{\min}(H)\le a$ means that some unit vector has energy at most $a$, and $\lambda_{\min}(H)\ge b$ that every unit vector has energy at least $b$. Problems on instances are transported to bit strings through the codec, which is the form the published `InQMA` takes.
-- source:
--   Hastings, Schmidhuber, On The Complexity of Redundancy-Free Quantum Hamiltonians, arXiv:2610.03697v1, Theorem 4, p. 26; Section VIII D, p. 29

import Mathlib
import Definitions.hex_04.hex_8e.Def_RedundancyFreeHam_Basic
import Definitions.hex_e6.hex_43.Def_ContinuumCoulombHardness

open Matrix
open OAI.ContinuumCoulomb OAI.ContinuumCoulomb.BinaryEncoding

namespace RedundancyFreeHam

/-!
# The local Hamiltonian problem for redundancy-free Pauli Hamiltonians (Theorem 4)

arXiv:2610.03697v1, Theorem 4, p. 26, with the parameters of Section VIII D, p. 29.

* An instance is `(n, terms, (a, b))`: the number of qubits `n` (written in unary), a list of
  terms `(c_j, P_j)` with `c_j` a binary rational and the Pauli string `P_j` given sparsely as a
  list of `(qubit, letter)` pairs (`letter ∈ {1, 2, 3}` for `X, Y, Z`, distinct qubits `< n`),
  and thresholds `a, b`.
* Promise (`LHValid c`): every `P_j` has locality at most five, `|c_j| ≤ 1`, the family `(P_j)`
  is Pauli redundancy-free, every `P_j` anticommutes with at most 26 others, and
  `b − a ≥ (n + 1)^{−c}` (inverse-polynomial promise gap of exponent `c`).
* YES: the ground energy `λ_min(H) ≤ a` (some unit vector has energy `≤ a`); NO: `λ_min(H) ≥ b`
  (every unit vector has energy `≥ b`), with `H = Σ_j c_j P_j`.
* `encodedProblem` transports a promise problem on instances to bit strings through a codec,
  which is the form the published `InQMA` takes.
-/

/-- A codec's encoding is injective. -/
theorem codec_injective {α : Type} (C : Codec α) : Function.Injective C.encode := by
  intro x y hxy
  have hx := C.read_encode x []
  have hy := C.read_encode y []
  rw [hxy, hy] at hx
  exact (Prod.mk.inj hx).1.symm

/-- A promise problem on instances, transported to bit strings by a codec. -/
def encodedProblem {α : Type} (C : Codec α) (P : PromiseProblem α) : PromiseProblem BitString where
  yes := C.encode '' P.yes
  no := C.encode '' P.no
  disjoint := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    obtain rfl := codec_injective C hxy
    exact Set.disjoint_left.mp P.disjoint hx hy

/-- Instances `(n, terms, (a, b))`. -/
abbrev LHInstance := ℕ × (List (BinaryRational × List (ℕ × ℕ)) × (BinaryRational × BinaryRational))

/-- Encoding of instances; `n` is written in unary. -/
def lhCodec : Codec LHInstance :=
  pair unary (pair (list (pair binaryRationalCodec (list (pair natural natural))))
    (pair binaryRationalCodec binaryRationalCodec))

/-- The Pauli string on `Fin n` of a sparse term (letter `0` on unlisted qubits). -/
def sparseString (n : ℕ) (l : List (ℕ × ℕ)) : Fin n → Fin 4 :=
  fun q => ⟨((l.lookup q.val).getD 0) % 4, Nat.mod_lt _ (by norm_num)⟩

/-- The `j`-th term's Pauli string. -/
def lhString (x : LHInstance) (j : Fin x.2.1.length) : Fin x.1 → Fin 4 :=
  sparseString x.1 (x.2.1.get j).2

/-- The `j`-th coefficient. -/
def lhCoeff (x : LHInstance) (j : Fin x.2.1.length) : ℝ := (((x.2.1.get j).1.value : ℚ) : ℝ)

/-- `H = Σ_j c_j P_j`. -/
def lhHam (x : LHInstance) : Matrix (QBasis (Fin x.1)) (QBasis (Fin x.1)) ℂ :=
  hamiltonian (lhCoeff x) (fun j => pauliString (lhString x j))

/-- Syntactic well-formedness: qubits `< n`, letters in `{1, 2, 3}`, no qubit listed twice. -/
def LHWellFormed (x : LHInstance) : Prop :=
  ∀ t ∈ x.2.1, (∀ p ∈ t.2, p.1 < x.1 ∧ 1 ≤ p.2 ∧ p.2 ≤ 3) ∧ (t.2.map Prod.fst).Nodup

/-- The promise of Theorem 4 with gap exponent `c`. -/
def LHValid (c : ℕ) (x : LHInstance) : Prop :=
  LHWellFormed x ∧ (∀ j, weight (lhString x j) ≤ 5) ∧ (∀ j, |lhCoeff x j| ≤ 1) ∧
    PauliRedundancyFree (lhString x) ∧ acDegree (lhString x) ≤ 26 ∧
    (((x.2.2.1.value : ℚ) : ℝ)) + 1 / ((x.1 : ℝ) + 1) ^ c ≤ (((x.2.2.2.value : ℚ) : ℝ))

/-- The local Hamiltonian problem for redundancy-free Pauli Hamiltonians (locality `≤ 5`,
coefficients `≤ 1`, anticommutation-degree `≤ 26`, promise gap `(n + 1)^{−c}`). -/
noncomputable def lhProblem (c : ℕ) : PromiseProblem LHInstance where
  yes := {x | LHValid c x ∧ ∃ ψ : QBasis (Fin x.1) → ℂ, star ψ ⬝ᵥ ψ = 1 ∧
    (star ψ ⬝ᵥ (lhHam x *ᵥ ψ)).re ≤ (((x.2.2.1.value : ℚ) : ℝ))}
  no := {x | LHValid c x ∧ ∀ ψ : QBasis (Fin x.1) → ℂ, star ψ ⬝ᵥ ψ = 1 →
    (((x.2.2.2.value : ℚ) : ℝ)) ≤ (star ψ ⬝ᵥ (lhHam x *ᵥ ψ)).re}
  disjoint := by
    rw [Set.disjoint_left]
    rintro x ⟨hv, ψ, hψ, ha⟩ ⟨_, hb⟩
    have h1 := hb ψ hψ
    have hpos : (0 : ℝ) < 1 / ((x.1 : ℝ) + 1) ^ c := by positivity
    have := hv.2.2.2.2.2
    linarith

end RedundancyFreeHam


