-- Prove2me | Definitions.hex_25.hex_bd.Def_ObfArbQC_PathRec_Defs
-- name    : ObfArbQC_PathRec_Defs
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:27:20.468192+00:00
-- url     : https://prove2.me/theorems/25bddd6e-c7d5-56d2-a8cc-cab2797fcdad
-- title:
--   The S-preserving path-recording oracle (Definition 3.17 with (5), (6)) and the qubit encoding of relations
-- statement:
--   The path-recording oracle of [MH25] (Definition 3.17) and its $S$-preserving extension (Section 3.4). For a multiset $R=\{(x_1,y_1),\dots,(x_t,y_t)\}$ of pairs, $\mathrm{Dom}(R)$ and $\mathrm{Im}(R)$ are its sets of first and second components, and $|R\rangle$ is the normalization of $\sum_{\pi\in\mathrm{Sym}_t}|x_{\pi(1)},y_{\pi(1)},\dots,x_{\pi(t)},y_{\pi(t)}\rangle$ in $\bigoplus_{t=0}^{d}(\mathbb C^d\otimes\mathbb C^d)^{\otimes t}$. For $x\in[d]$ and multisets $L,R$ of length less than $d$,
--   $$O^L_{\mathsf{record}}|x\rangle|L\rangle|R\rangle=\sum_{y\in[d]\setminus\mathrm{Im}(L\cup R)}\frac{1}{\sqrt{d-|\mathrm{Im}(L\cup R)|}}|y\rangle|L\cup\{(x,y)\}\rangle|R\rangle,$$
--   $$O^R_{\mathsf{record}}|x\rangle|L\rangle|R\rangle=\sum_{y\in[d]\setminus\mathrm{Dom}(L\cup R)}\frac{1}{\sqrt{d-|\mathrm{Dom}(L\cup R)|}}|y\rangle|L\rangle|R\cup\{(y,x)\}\rangle,$$
--   and, by (5) and (6), both act as the identity on $|x\rangle|L\rangle|R\rangle$ for $x\in\{0,1\}^n\setminus[d]$. The **$S$-preserving path-recording oracle** is
--   $$\mathcal O_{\mathsf{record}}=O^L_{\mathsf{record}}\big(\mathrm{Id}-O^R_{\mathsf{record}}O^{R,\dagger}_{\mathsf{record}}\big)+\big(\mathrm{Id}-O^L_{\mathsf{record}}O^{L,\dagger}_{\mathsf{record}}\big)O^{R,\dagger}_{\mathsf{record}}.$$
--   The experiment $\Pr_{L\leftarrow|\varnothing\rangle,R\leftarrow|\varnothing\rangle}[1\leftarrow\mathcal A^{\mathcal O_{\mathsf{record}},\mathcal O^\dagger_{\mathsf{record}}}]$ runs the adversary against the stateful oracle whose memory is the pair of relation registers, initialized to $|\varnothing\rangle|\varnothing\rangle$.
--
--   For the efficiency claim of Lemma 3.19, a relation of at most $q$ pairs is encoded on $q+2nq$ qubits (its size in unary, then its pairs in increasing order, $2n$ bits each), and $|x\rangle|L\rangle|R\rangle$ by $|x,\mathrm{code}(L),\mathrm{code}(R)\rangle$ followed by ancillas $|0\rangle$.
--
--   **Formalization Note** Relation registers hold sequences of pairs of $n$-bit strings; only pairs in $[d]^2$ are ever reached from $|\varnothing\rangle$. $O^L$ and $O^R$ are $0$ on the orthogonal complement of the vectors on which the definition prescribes them.
-- source:
--   Huang, Tang, Obfuscation of Arbitrary Quantum Circuits (via Subspace-Preserving Pseudorandom Unitary), arXiv:2601.08969v2, Section 3.4, Definition 3.17 and (5), (6), pp. 23-25 (PDF 23-25)

import Mathlib
import Definitions.hex_4a.hex_81.Def_ObfArbQC_Prelim_Query
import Definitions.hex_84.hex_9d.Def_ObfArbQC_Prelim_Compute

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace ObfArbQC

open QAlgorithms.Complexity MeasureTheory

/-! # The subspace-preserving path-recording oracle (Section 3.4, pp. 23-25)

Huang, Tang, arXiv:2601.08969v2, Definition 3.17 ([MH25]) and its extension (5), (6) to
`n` qubits with `S = span{|x⟩ : x ∈ {0,1}^n ∖ [d]}`.

**Relation registers.** A register `L` (or `R`) holds a state of `⊕_{t=0}^{d} (ℂ^d ⊗ ℂ^d)^{⊗t}`,
spanned by `|x₁, y₁, …, x_t, y_t⟩`. Its basis is `RelSeq n D`: sequences of at most `D` pairs.
Pairs are pairs of `n`-bit strings; only pairs in `[d]²` ever occur. For a multiset `R` of pairs,
`|R⟩` is the normalized uniform superposition of all orderings of `R` (p. 23). -/

/-- Basis of `⊕_{t=0}^{D} (ℂ^{2^n} ⊗ ℂ^{2^n})^{⊗t}`: a length `t ≤ D` and `t` pairs. -/
abbrev RelSeq (n D : ℕ) := Σ t : Fin (D + 1), Fin t → Bits n × Bits n

instance (n D : ℕ) : DecidableEq (RelSeq n D) := fun a b => by
  unfold RelSeq at a b; exact inferInstance

instance (n D : ℕ) : Fintype (RelSeq n D) := by unfold RelSeq; infer_instance

/-- The multiset of pairs of a sequence. -/
def seqMS {n D : ℕ} (s : RelSeq n D) : Multiset (Bits n × Bits n) := (List.ofFn s.2 : List _)

/-- The number of sequences (orderings) of a multiset `R`. -/
def numOrders {n D : ℕ} (R : Multiset (Bits n × Bits n)) : ℕ :=
  (Finset.univ.filter fun s : RelSeq n D => seqMS s = R).card

/-- `|R⟩`: the normalization of `Σ_{π ∈ Sym_t} |x_{π(1)}, y_{π(1)}, …, x_{π(t)}, y_{π(t)}⟩` (p. 23),
i.e. the uniform superposition of the distinct orderings of `R`. -/
def relVec {n D : ℕ} (R : Multiset (Bits n × Bits n)) : RelSeq n D → ℂ :=
  fun s => if seqMS s = R then ((Real.sqrt (numOrders (D := D) R))⁻¹ : ℝ) else 0

/-- All multisets of pairs of size at most `D` (the relations the register can hold). -/
def allRels (n D : ℕ) : Finset (Multiset (Bits n × Bits n)) :=
  Finset.univ.image (seqMS (n := n) (D := D))

/-- `Dom(R) ∩ [d]`… the domain `{x : ∃ y, (x, y) ∈ R}`. -/
def relDom {n : ℕ} (R : Multiset (Bits n × Bits n)) : Finset (Bits n) := (R.map Prod.fst).toFinset

/-- The image `{y : ∃ x, (x, y) ∈ R}`. -/
def relIm {n : ℕ} (R : Multiset (Bits n × Bits n)) : Finset (Bits n) := (R.map Prod.snd).toFinset

/-- The rank-one operator `|u⟩⟨v|`. -/
def outer {ι : Type*} (u v : ι → ℂ) : Op ι := fun a b => u a * star (v b)

/-- The joint basis of query register `A` and relation registers `L`, `R`. -/
abbrev PRSpace (n D : ℕ) := Bits n × (RelSeq n D × RelSeq n D)

/-- The vector `|x⟩_A |L⟩_L |R⟩_R`. -/
def prVec {n D : ℕ} (x : Bits n) (L R : Multiset (Bits n × Bits n)) : PRSpace n D → ℂ :=
  fun z => ket x z.1 * relVec L z.2.1 * relVec R z.2.2

/-- **Definition 3.17** (p. 23) extended by (5) (p. 24): the operator `O^L_record` on `n` qubits with
`d = |[d]|`, relation registers of length at most `d`:
* for `x ∈ [d]` and multisets `L, R` of length less than `d`:
  `O^L|x⟩|L⟩|R⟩ = Σ_{y ∈ [d] ∖ Im(L ∪ R)} (d − |Im(L ∪ R)|)^{−1/2} |y⟩|L ∪ {(x, y)}⟩|R⟩`;
* for `x ∉ [d]` and all multisets `L, R`: `O^L|x⟩|L⟩|R⟩ = |x⟩|L⟩|R⟩`;
and `0` on the orthogonal complement of these vectors. -/
def recL (n d : ℕ) : Op (PRSpace n d) :=
  ∑ x : Bits n, ∑ L ∈ allRels n d, ∑ R ∈ allRels n d,
    if bval x < d then
      (if Multiset.card L < d ∧ Multiset.card R < d then
        outer (fun z => ∑ y : Bits n,
            if bval y < d ∧ y ∉ relIm (L + R) then
              ((Real.sqrt ((d : ℝ) - (relIm (L + R)).card))⁻¹ : ℝ) *
                prVec (D := d) y (L + {(x, y)}) R z
            else 0)
          (prVec (D := d) x L R)
      else 0)
    else outer (prVec (D := d) x L R) (prVec (D := d) x L R)

/-- **Definition 3.17** (p. 23) extended by (6) (p. 24): the operator `O^R_record`:
* for `x ∈ [d]` and multisets `L, R` of length less than `d`:
  `O^R|x⟩|L⟩|R⟩ = Σ_{y ∈ [d] ∖ Dom(L ∪ R)} (d − |Dom(L ∪ R)|)^{−1/2} |y⟩|L⟩|R ∪ {(y, x)}⟩`;
* for `x ∉ [d]` and all multisets `L, R`: `O^R|x⟩|L⟩|R⟩ = |x⟩|L⟩|R⟩`. -/
def recR (n d : ℕ) : Op (PRSpace n d) :=
  ∑ x : Bits n, ∑ L ∈ allRels n d, ∑ R ∈ allRels n d,
    if bval x < d then
      (if Multiset.card L < d ∧ Multiset.card R < d then
        outer (fun z => ∑ y : Bits n,
            if bval y < d ∧ y ∉ relDom (L + R) then
              ((Real.sqrt ((d : ℝ) - (relDom (L + R)).card))⁻¹ : ℝ) *
                prVec (D := d) y L (R + {(y, x)}) z
            else 0)
          (prVec (D := d) x L R)
      else 0)
    else outer (prVec (D := d) x L R) (prVec (D := d) x L R)

/-- **The `S`-preserving path-recording oracle** (Definition 3.17 with (5), (6), pp. 23-24):
`O_record = O^L (Id − O^R O^{R,†}) + (Id − O^L O^{L,†}) O^{R,†}`. -/
def recO (n d : ℕ) : Op (PRSpace n d) :=
  recL n d * (1 - recR n d * (recR n d)ᴴ) + (1 - recL n d * (recL n d)ᴴ) * (recR n d)ᴴ

/-- The initial state `|∅⟩_L |∅⟩_R` of the relation registers. -/
def emptyRel (n D : ℕ) : Op (RelSeq n D × RelSeq n D) :=
  outer (fun z => relVec (D := D) 0 z.1 * relVec (D := D) 0 z.2)
    (fun z => relVec (D := D) 0 z.1 * relVec (D := D) 0 z.2)

/-- `Pr_{L←|∅⟩, R←|∅⟩}[1 ← A^{O_record, O†_record}]`: the adversary interacts with the stateful oracle
whose memory is the pair of relation registers, initialized to `|∅⟩|∅⟩`, forward queries applying
`O_record` and inverse queries `O†_record` to query register ⊗ memory. -/
def acceptRec {n t : ℕ} (d : ℕ) (A : QAdv (Bits n) t) : ℝ :=
  A.accept (emptyRel n d) (fun b => conjBy (if b then (recO n d)ᴴ else recO n d))

/-! ## Qubit encoding of the relation registers (for the efficiency statement of Lemma 3.19) -/

/-- The pair `(x, y)` of `n`-bit strings as the number `x·2^n + y`. -/
def pairCode {n : ℕ} (p : Bits n × Bits n) : ℕ := bval p.1 * 2 ^ n + bval p.2

/-- The qubit encoding of a relation with at most `q` pairs on `q + 2nq` qubits: the size in unary
(first `|R|` bits `1`), then the pairs in increasing order of `pairCode`, `2n` bits each, then zeros. -/
def relCode (n q : ℕ) (R : Multiset (Bits n × Bits n)) : Bits (q + q * (2 * n)) :=
  let sorted := (R.map pairCode).sort (· ≤ ·)
  fun i =>
    if (i : ℕ) < q then decide ((i : ℕ) < Multiset.card R)
    else
      let j := (i : ℕ) - q
      let e := j / (2 * n)
      let b := j % (2 * n)
      (sorted.getD e 0).testBit (2 * n - 1 - b)

/-- The encoding isometry: `|x⟩|L⟩|R⟩ ↦ |x, code(L), code(R)⟩ ⊗ |0…0⟩` on the first `n + 2(q + 2nq)` of
`w` wires, for relations of size at most `q`. -/
def relEnc (n d q w : ℕ) : Matrix (Bits w) (PRSpace n d) ℂ :=
  ∑ x : Bits n, ∑ L ∈ allRels n d, ∑ R ∈ allRels n d,
    if Multiset.card L ≤ q ∧ Multiset.card R ≤ q then
      fun z a =>
        (if ∀ i : Fin w, z i =
            (if h : (i : ℕ) < n then x ⟨i, h⟩
             else if h' : (i : ℕ) < n + (q + q * (2 * n)) then relCode n q L ⟨i - n, by omega⟩
             else if h'' : (i : ℕ) < n + 2 * (q + q * (2 * n)) then
               relCode n q R ⟨i - n - (q + q * (2 * n)), by omega⟩
             else false)
          then 1 else 0) * star (prVec (D := d) x L R a)
    else 0

/-- The projector onto `span{|x⟩|L⟩|R⟩ : |L| + |R| < q}`. -/
def relBelow (n d q : ℕ) : Op (PRSpace n d) :=
  ∑ x : Bits n, ∑ L ∈ allRels n d, ∑ R ∈ allRels n d,
    if Multiset.card L + Multiset.card R < q then
      outer (prVec (D := d) x L R) (prVec (D := d) x L R) else 0

/-- The unitary of a program without oracle queries (product of its gates, in order). -/
def Prog.uMat {i o : ℕ} (P : Prog 0 noPorts i o) : QOp P.w :=
  P.instrs.foldl (fun M g => match g with
    | .gate g => gateMat g * M
    | .query p _ _ _ => p.elim0) 1

end ObfArbQC


