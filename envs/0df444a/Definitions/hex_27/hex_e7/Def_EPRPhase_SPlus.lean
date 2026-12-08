-- Prove2me | Definitions.hex_27.hex_e7.Def_EPRPhase_SPlus
-- name    : EPRPhase_SPlus
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:25.368759+00:00
-- url     : https://prove2.me/theorems/27e7c1f9-b523-596d-9a52-751ca23358e1
-- title:
--   The $S^+$-Hamiltonian problem (Definition 1) at weight/gap exponent $c$, and $\mathrm{Toy}(s)$
-- statement:
--   Definition 1 (p. 4) with the promise of the Local Hamiltonian problem (§1.1, p. 2). For a finite list $S$ of local terms and an exponent $c\in\mathbb N$:
--   - An instance is a number of qubits $n$, a list of weighted terms $(i,q,w)$ (the term $S_i$ placed on an ordered tuple $q$ of distinct qubits $<n$ of the term's locality, with a rational weight $w$), and rational thresholds $a,b$.
--   - It is valid if every weight satisfies $0<w\le(n+1)^c$, every weight and threshold has a code of at most $(n+1)^c$ bits, the pairs (term, tuple) are pairwise distinct, and $b-a\ge(n+1)^{-c}$.
--   - $H=\sum_\ell w_\ell H_\ell$. YES instances: valid with $\lambda_{\min}(H)\le a$; NO instances: valid with $\lambda_{\min}(H)\ge b$.
--   - $\mathrm{Toy}(s)$ is the $\{J(s)\}^+$-Hamiltonian problem (p. 2).
--   - Instances are bit strings through a fixed injective binary code; complexity classes are applied to the image of the problem under this code (the published `SingleInteraction.onCodes`).
-- source:
--   Marwaha, Sud, A complexity phase transition at the EPR Hamiltonian, arXiv:2604.13026v1, Definition 1, p. 4; §1.1, p. 2

import Mathlib
import Definitions.hex_e6.hex_43.Def_ContinuumCoulombHardness
import Definitions.hex_7f.hex_fa.Def_SingleInteraction_Supplement_Linalg
import Definitions.hex_0f.hex_b0.Def_EPRPhase_Pauli

/-!
# The `S⁺`-Hamiltonian problem (Definition 1) and the toy problem `Toy(s)`

Marwaha and Sud, arXiv:2604.13026v1: the `k`-Local Hamiltonian problem (§1.1, p. 2: "given
thresholds `a` and `b` with `b − a ≥ 1/poly(n)`, determine whether the ground-state energy of a
`k`-local `H` on `n` qubits is at most `a` or at least `b`"), Definition 1 (p. 4: "`H = Σ_ℓ w_ℓ H_ℓ`,
where each `H_ℓ ∈ S` and `0 < w_ℓ ≤ poly(n)`"), and `Toy(s)` (p. 2).

Conventions.
* A term set `S` is a list of local terms (`LocalTerm`, possibly of different localities); an
  instance refers to a term by its position in the list.
* A Hamiltonian description is the number of qubits `n` and a list of terms `(i, q, w)`: the term
  `S[i]` placed on the ordered tuple `q` of qubits with the binary-rational weight `w`. It
  denotes `H = Σ w · (S[i] on q)`.
* "`poly(n)`" is one exponent `c`: weights satisfy `0 < w ≤ (n+1)^c`, every weight and threshold
  has a code of at most `(n+1)^c` bits, and `b − a ≥ (n+1)^{−c}`. The paper's single problem is the
  family `c ↦ KPlus S c`; hardness is stated for some `c` and membership for every `c`.
* The pairs (term, tuple) of an instance are pairwise distinct, so an instance has at most
  `|S| · n^k` terms; ordered tuples `(u, v)` and `(v, u)` are different.
* The ground-state energy is the published `SingleInteraction.Supplement.lamMin` (the least
  eigenvalue of a Hermitian matrix).
* Complexity classes apply to bit-string promise problems; an instance problem is moved to bit strings
  by the published `SingleInteraction.onCodes sPlusCodec` (images of the YES and NO sets under the
  injective code).
-/

noncomputable section

open OAI.ContinuumCoulomb OAI.ContinuumCoulomb.BinaryEncoding SingleInteraction.Supplement

namespace EPRPhase

/-- A Hamiltonian description: `n` qubits and a list of weighted terms `(term index, ordered qubit
tuple, weight)`. -/
structure HamDesc where
  /-- number of qubits -/
  n : ℕ
  /-- the weighted terms `(i, q, w)` -/
  terms : List (ℕ × List ℕ × BinaryRational)

/-- The bijection of Hamiltonian descriptions with their components. -/
def hamDescEquiv : HamDesc ≃ ℕ × List (ℕ × List ℕ × BinaryRational) where
  toFun h := (h.n, h.terms)
  invFun p := ⟨p.1, p.2⟩
  left_inv h := by cases h; rfl
  right_inv p := by cases p; rfl

/-- The code of a Hamiltonian description: `n` in unary, then the list of terms. -/
def hamCodec : Codec HamDesc :=
  BinaryEncoding.equiv
    (pair unary (BinaryEncoding.list (pair natural (pair (BinaryEncoding.list natural)
      binaryRationalCodec))))
    hamDescEquiv

/-- A description is a valid `S⁺`-Hamiltonian for the exponent `c` (Definition 1): every term
refers to a term of `S`, its tuple has the term's locality, entries `< n` and no repetition, its
weight is a binary rational with `0 < w ≤ (n+1)^c` and a code of at most `(n+1)^c` bits; the pairs
(term, tuple) are pairwise distinct. -/
def HamDesc.Valid (S : List LocalTerm) (c : ℕ) (h : HamDesc) : Prop :=
  (∀ t ∈ h.terms, ∃ hS : t.1 < S.length,
      t.2.1.length = (S[t.1]'hS).1 ∧ (∀ v ∈ t.2.1, v < h.n) ∧ t.2.1.Nodup ∧
      0 < t.2.2.denominator ∧ 0 < (t.2.2.value : ℝ) ∧
      (t.2.2.value : ℝ) ≤ ((h.n : ℝ) + 1) ^ c ∧
      (binaryRationalCodec.encode t.2.2).length ≤ (h.n + 1) ^ c) ∧
    (h.terms.map fun t => (t.1, t.2.1)).Nodup

/-- The operator `w · (S[i] on q)` of one weighted term on `n` qubits (`0` if `i` is out of range). -/
def termOp (S : List LocalTerm) (n : ℕ) (t : ℕ × List ℕ × BinaryRational) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  match S[t.1]? with
  | some h => (((t.2.2.value : ℝ) : ℂ)) • placeOp h.2 (fun j => t.2.1.getD j.val 0)
  | none => 0

/-- The Hamiltonian `H = Σ_ℓ w_ℓ H_ℓ` of a description. -/
def HamDesc.ham (S : List LocalTerm) (h : HamDesc) :
    Matrix (Fin h.n → Fin 2) (Fin h.n → Fin 2) ℂ :=
  (h.terms.map (termOp S h.n)).sum

/-- An input of the `S⁺`-Hamiltonian problem: a Hamiltonian description and thresholds `a, b`. -/
structure SPlusInstance where
  /-- the Hamiltonian -/
  ham : HamDesc
  /-- the YES threshold -/
  a : BinaryRational
  /-- the NO threshold -/
  b : BinaryRational

/-- The bijection of instances with their components. -/
def sPlusEquiv : SPlusInstance ≃ HamDesc × (BinaryRational × BinaryRational) where
  toFun x := (x.ham, x.a, x.b)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by rcases p with ⟨h, a, b⟩; rfl

/-- The code of an instance. -/
def sPlusCodec : Codec SPlusInstance :=
  BinaryEncoding.equiv (pair hamCodec (pair binaryRationalCodec binaryRationalCodec)) sPlusEquiv

/-- Valid thresholds on `n` qubits for the exponent `c`: positive denominators, codes of at most
`(n+1)^c` bits, and `b − a ≥ (n+1)^{−c}`. -/
def ThresholdsOK (n c : ℕ) (a b : BinaryRational) : Prop :=
  0 < a.denominator ∧ 0 < b.denominator ∧
    (binaryRationalCodec.encode a).length ≤ (n + 1) ^ c ∧
    (binaryRationalCodec.encode b).length ≤ (n + 1) ^ c ∧
    (((n : ℝ) + 1) ^ c)⁻¹ ≤ (b.value : ℝ) - (a.value : ℝ)

/-- A valid instance of the `S⁺`-Hamiltonian problem for the exponent `c`. -/
def SPlusInstance.Valid (S : List LocalTerm) (c : ℕ) (x : SPlusInstance) : Prop :=
  x.ham.Valid S c ∧ ThresholdsOK x.ham.n c x.a x.b

theorem SPlusInstance.Valid.lt {S : List LocalTerm} {c : ℕ} {x : SPlusInstance}
    (h : x.Valid S c) : (x.a.value : ℝ) < (x.b.value : ℝ) := by
  have hpos : (0 : ℝ) < (((x.ham.n : ℝ) + 1) ^ c)⁻¹ := by positivity
  linarith [h.2.2.2.2.2]

/-- The `S⁺`-Hamiltonian problem at the exponent `c` (Definition 1, p. 4, with the promise of §1.1,
p. 2): YES if `λ_min(H) ≤ a`, NO if `λ_min(H) ≥ b`, on valid instances. -/
def KPlus (S : List LocalTerm) (c : ℕ) : PromiseProblem SPlusInstance where
  yes := {x | x.Valid S c ∧ lamMin (x.ham.ham S) ≤ (x.a.value : ℝ)}
  no := {x | x.Valid S c ∧ (x.b.value : ℝ) ≤ lamMin (x.ham.ham S)}
  disjoint := by
    rw [Set.disjoint_left]
    rintro x ⟨hv, h1⟩ ⟨-, h2⟩
    exact absurd (h2.trans h1) (not_le.mpr hv.lt)

/-- `Toy(s)` (p. 2): the `{J(s)}⁺`-Hamiltonian problem, `H = Σ_{(i,j)∈E} w_ij J(s)_ij` with positive
weights, at the exponent `c`. -/
def Toy (s : ℝ) (c : ℕ) : PromiseProblem SPlusInstance :=
  KPlus [twoLocal (toyTerm s)] c

end EPRPhase


