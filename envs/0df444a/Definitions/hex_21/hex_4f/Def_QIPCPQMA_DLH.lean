-- Prove2me | Definitions.hex_21.hex_4f.Def_QIPCPQMA_DLH
-- name    : QIPCPQMA_DLH
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:29.962054+00:00
-- url     : https://prove2.me/theorems/214f3aa2-be00-547e-8739-897216c9cdc9
-- title:
--   Dual-basis projector Hamiltonians, the problem $\mathcal{DLH}(k,a,b)$, QMA-completeness
-- statement:
--   1. **$W$ projection** (Definition 5.1): for $W\in\{X,Z\}$ and $f:\mathbb F_2^k\to\mathbb F_2$, the operator $\frac{I+W_f}{2}$ acting on a register $S$ of $k$ qubits, $W_f=\sum_x(-1)^{f(x)}S_W|x\rangle\langle x|S_W$. (The printed "$I+W_f/2$" is a typo; the display shows $(I+W_f)/2$.)
--   2. **Dual-basis projector Hamiltonian** (Definition 5.2): $H=\frac1m\sum_{i\in[m]}H_i$ on $n$ qubits, a uniform average of $X$ and $Z$ projections; it is $k$-local if each $H_i$ acts on at most $k$ qubits.
--   3. **$\mathcal{DLH}(k,a,b)$** (Definition 5.3), for $a(n)<b(n)$: yes-instances are $k(n)$-local such $H$ on $n$ qubits with $\lambda_{\min}(H)\le a(n)$, no-instances those with $\lambda_{\min}(H)\ge b(n)$.
--   4. A promise problem is **QMA-complete** if it is in QMA and every problem in QMA reduces to it by a polynomial-time map sending yes-instances to yes-instances and no-instances to no-instances.
--
--   Following the Section 5 preamble (terms "not necessarily local but efficiently sampleable and computable"), an instance is the binary string encoding $n$ and the list of terms, each term given by its basis, the list of qubits $S$ it acts on, and a NAND circuit computing $f$.
--
--   **Formalization Note** $\lambda_{\min}(H)\le a$ is stated as the existence of a unit vector of energy at most $a$, and $\lambda_{\min}(H)\ge b$ as every unit vector having energy at least $b$ (equivalent for Hermitian $H$). QMA is the published `QMAPerfectCompleteness.Main.QMA`; reductions are the published `QAlgorithms.Complexity.PromiseReduces`. The requirement of Definition 5.3 that $a,b$ be non-decreasing is not built in: it plays no role in the two sets and the parameters $a(n)=2^{-p(n)}$ of Theorem 5.4 and Corollary 5.7 violate it.
-- source:
--   Baocheng Sun, Thomas Vidick, Probabilistically Checking Quantum Proofs, with Interaction, arXiv:2606.09588v1, p. 22, PDF 25, Definitions 5.1-5.3 and the Section 5 preamble

import Definitions.hex_ac.hex_95.Def_QIPCPQMA_CSS
import Definitions.hex_ef.hex_a0.Def_QMAPerfectCompleteness_Main_Classes

/-!
# Dual-basis projector Hamiltonians, the problem `DLH(k, a, b)`, QMA-completeness

Baocheng Sun, Thomas Vidick, *Probabilistically Checking Quantum Proofs, with Interaction*,
arXiv:2606.09588v1, Definitions 5.1–5.3 (p. 22, PDF 25).

The Section 5 preamble describes the terms as "not necessarily local but efficiently sampleable
and computable". An instance is therefore encoded by its number of qubits `n` and the list of
its terms, each term given by its basis `W ∈ {X, Z}`, the list `S` of qubits it acts on, and a
Boolean (NAND) circuit computing `f : 𝔽₂^{|S|} → 𝔽₂`. Instances are binary strings
(`QAlgorithms.Complexity.Str`); QMA is the published `QMAPerfectCompleteness.Main.QMA`.
-/

namespace QIPCPQMA

open Matrix
open QAlgorithms.Complexity (Str encNat PromiseProblem PromiseReduces)

/-- A Boolean circuit as a straight-line NAND program: on input `x ∈ {0,1}^k` the wires are
`x_0, …, x_{k-1}` followed by one wire per gate; gate `(a, b)` computes `¬(w_a ∧ w_b)` from
earlier wires (an out-of-range index reads `0`). The output is the last wire. -/
structure NandCircuit where
  /-- The gates in order. -/
  gates : List (ℕ × ℕ)

/-- All wire values of a NAND circuit on input `x`. -/
def NandCircuit.wires (c : NandCircuit) (x : List Bool) : List Bool :=
  c.gates.foldl (fun ws g => ws ++ [!(ws.getD g.1 false && ws.getD g.2 false)]) x

/-- The Boolean function `𝔽₂^k → 𝔽₂` computed by a NAND circuit (output = last wire). -/
def NandCircuit.eval (c : NandCircuit) {k : ℕ} (x : F2Vec k) : ZMod 2 :=
  if (c.wires (List.ofFn fun i => decide (x i = 1))).getLastD false then 1 else 0

/-- A term of a dual-basis projector Hamiltonian on `n` qubits (Definition 5.1): an `X` or `Z`
projection `(I + W_f)/2` on the register `S = supp` (a list of qubits) with `f` computed by
`circ`. -/
structure DBPTerm (n : ℕ) where
  /-- `true` for an `X` projection, `false` for a `Z` projection. -/
  isX : Bool
  /-- The register `S` the term acts on, as a list of qubits. -/
  supp : List (Fin n)
  /-- A circuit computing `f : 𝔽₂^{|S|} → 𝔽₂`. -/
  circ : NandCircuit

/-- An instance: a number of qubits and a list of terms. -/
structure DBPInstance where
  /-- Number of qubits. -/
  n : ℕ
  /-- The terms `H_1, …, H_m`. -/
  terms : List (DBPTerm n)

/-- The value `f(y_S)` of a term's function on the restriction of `y ∈ 𝔽₂^n` to `S`. -/
def DBPTerm.fval {n : ℕ} (t : DBPTerm n) (y : F2Vec n) : ZMod 2 :=
  t.circ.eval (k := t.supp.length) fun j => y (t.supp.get j)

/-- Definition 5.1: the `W` projection `(I + W_f)/2` acting on `S`, with
`W_f = ∑_x (-1)^{f(x)} S_W |x⟩⟨x| S_W`; on `n` qubits it equals
`S (∑_y 1(f(y_S) = 0) |y⟩⟨y|) S` with `S = H^{⊗n}` for `X` and `S = I` for `Z`. -/
noncomputable def DBPTerm.matrix {n : ℕ} (t : DBPTerm n) : Matrix (F2Vec n) (F2Vec n) ℂ :=
  let D : Matrix (F2Vec n) (F2Vec n) ℂ := Matrix.diagonal fun y => if t.fval y = 0 then 1 else 0
  if t.isX then hadamardN n * D * hadamardN n else D

/-- Definition 5.2: `H = (1/m) ∑_{i ∈ [m]} H_i`. -/
noncomputable def DBPInstance.hamiltonian (H : DBPInstance) : Matrix (F2Vec H.n) (F2Vec H.n) ℂ :=
  (1 / (H.terms.length : ℂ)) • (H.terms.map DBPTerm.matrix).sum

/-- The energy `⟨ψ|H|ψ⟩` (a real number, `H` being Hermitian). -/
noncomputable def DBPInstance.energy (H : DBPInstance) (ψ : QVec H.n) : ℝ :=
  (star ψ ⬝ᵥ (H.hamiltonian *ᵥ ψ)).re

/-- Definition 5.2: a well-formed `k`-local dual-basis projector Hamiltonian: at least one term,
each term acting on a list of distinct qubits of length at most `k(n)`. -/
def DBPInstance.Valid (k : ℕ → ℕ) (H : DBPInstance) : Prop :=
  H.terms ≠ [] ∧ ∀ t ∈ H.terms, t.supp.Nodup ∧ t.supp.length ≤ k H.n

/-- Self-delimiting binary encoding of an instance (all numbers in unary). -/
def DBPInstance.encode (H : DBPInstance) : Str :=
  encNat H.n ++ encNat H.terms.length ++
    H.terms.flatMap fun t =>
      encNat (if t.isX then 1 else 0) ++ encNat t.supp.length ++
        (t.supp.map fun q => encNat q.val).flatten ++ encNat t.circ.gates.length ++
        (t.circ.gates.map fun g => encNat g.1 ++ encNat g.2).flatten

/-- Decoding of an instance string (the instance it encodes, if any). -/
noncomputable def decodeDBP (x : Str) : Option DBPInstance := by
  classical
  exact if h : ∃ H : DBPInstance, H.encode = x then some (Classical.choose h) else none

/-- Definition 5.3, `S_yes`: strings encoding a `k`-local dual-basis projector Hamiltonian `H` on
`n` qubits with `λ_min(H) ≤ a(n)`, i.e. some unit vector has energy at most `a(n)`. -/
def dlhYes (k : ℕ → ℕ) (a : ℕ → ℝ) : Set Str :=
  {x | ∃ H, decodeDBP x = some H ∧ H.Valid k ∧ ∃ ψ : QVec H.n, nsq ψ = 1 ∧ H.energy ψ ≤ a H.n}

/-- Definition 5.3, `S_no`: strings encoding a `k`-local dual-basis projector Hamiltonian `H` on
`n` qubits with `λ_min(H) ≥ b(n)`, i.e. every unit vector has energy at least `b(n)`. -/
def dlhNo (k : ℕ → ℕ) (b : ℕ → ℝ) : Set Str :=
  {x | ∃ H, decodeDBP x = some H ∧ H.Valid k ∧ ∀ ψ : QVec H.n, nsq ψ = 1 → b H.n ≤ H.energy ψ}

/-- Definition 5.3: the promise problem `DLH(k, a, b)` (for `a(n) < b(n)`). -/
def DLH (k : ℕ → ℕ) (a b : ℕ → ℝ) (hab : ∀ n, a n < b n) : PromiseProblem where
  yes := dlhYes k a
  no := dlhNo k b
  disjoint := by
    rw [Set.disjoint_left]
    rintro x ⟨H, hd, -, ψ, hψ, he⟩ ⟨H', hd', -, hall⟩
    rw [hd] at hd'
    cases hd'
    have := hall ψ hψ
    linarith [hab H.n]

/-- `L` is QMA-complete: `L ∈ QMA` and every promise problem in QMA reduces to `L` by a
polynomial-time map sending yes-instances to yes-instances and no-instances to no-instances. -/
def QMAComplete (L : PromiseProblem) : Prop :=
  L ∈ QMAPerfectCompleteness.Main.QMA ∧ ∀ L' ∈ QMAPerfectCompleteness.Main.QMA, PromiseReduces L' L

end QIPCPQMA


