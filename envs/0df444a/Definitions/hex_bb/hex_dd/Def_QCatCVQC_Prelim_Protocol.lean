-- Prove2me | Definitions.hex_bb.hex_dd.Def_QCatCVQC_Prelim_Protocol
-- name    : QCatCVQC_Prelim_Protocol
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:30:04.07053+00:00
-- url     : https://prove2.me/theorems/bbdd51be-360a-500c-8828-e426325241f1
-- title:
--   Interactive protocols, provers, classical verifiers, extractors, QMA (Definition 4)
-- statement:
--   **Protocols.** An execution on $(\lambda,x)$ has $\ell$ rounds; in round $i$ the classical verifier sends a query $q_i$ and the quantum prover answers $a_i$; the verifier draws uniformly random coins $r$. One classical function computes every verifier message from $(1^\lambda,x,r,1^i,a_1,\dots,a_{i-1})$ and, at the end, the verdict.
--
--   **Provers.** A prover strategy has a memory of qubits: query registers, answer registers, an input region (the witness, or the advice of a cheating prover) and workspace in $|0\rangle$. In each round the query is XOR-ed into its register, the round's program runs, and the answer register is measured. A program is a sequence of gate sequences and bounded loops that repeat a gate sequence until a measured flag reads $1$ (this expresses expected-polynomial-time provers). Every measurement outcome is recorded; probabilities, acceptance $\Pr[(P(\rho),V)(1^\lambda,x)=1]$, expected running time, and the **residual joint state** of the witness register and an untouched reference register conditioned on the coins and all outcomes are defined from the Kraus operators of the execution.
--
--   A **QPT cheating prover** is a family of strategies with memory and size polynomial in $\lambda+|x|$ and no loops.
--
--   **Extractors** have coherent access to the prover's round unitaries and their inverses, act directly only on the message registers and their own wires, and receive one copy of the prover's initial state; $p_{\mathrm{ext}}$ is the probability that the extractor succeeds and the relation accepts its output.
--
--   **Definition 4.** $\mathcal L=(\mathcal L_{yes},\mathcal L_{no})\in\mathsf{QMA}_{a,b}$ if a uniformly generated verifier family $\{V_x\}$ on $p(n)$ witness qubits has completeness $\Pr[\mathrm{Accept}\leftarrow V_x(|w\rangle)]\ge a(n)$ for some $|w\rangle$ when $x\in\mathcal L_{yes}$ and soundness $\Pr[\mathrm{Accept}\leftarrow V_x(|\psi\rangle)]<b(n)$ for every state when $x\in\mathcal L_{no}$. $M_x$ is the witness acceptance operator. The relation $\mathcal R_\pm$ of Theorem 11 accepts $(z,\sigma)$ with the effect $|0\rangle\langle0|\otimes M_x+|1\rangle\langle1|\otimes\overline{M_x}$.
--
--   **Formalization Note** The verifier speaks first in every round (empty messages are allowed); measuring answers at the end of each round is the deferred-measurement normal form. Cheating provers may depend on $x$; for guarantees uniform over the allowed instances this is equivalent to provers that read $x$.
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, pp. 16-20 (PDF 19-23), Definition 4 and Section 3.4; pp. 36-37 (PDF 39-40), notation of Section 6.1

import Mathlib
import Definitions.hex_33.hex_ee.Def_QCatCVQC_Prelim_Compute

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

noncomputable section

namespace QCatCVQC

open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-! # Interactive protocols between a quantum prover and a classical verifier

Kalai, Khurana, Raizes, arXiv:2602.09282v2, Section 3.4 (pp. 17–20, PDF 20–23) and the notation of
Section 6.1 (pp. 36–37, PDF 39–40).

**Messages.** An execution for security parameter `λ` and instance `x` has `ℓ` rounds; in round `i`
the verifier sends a query `q_i` of `qlen` bits and the prover answers `a_i` of `alen` bits; the
verifier draws `coins` uniformly random bits. These numbers form the protocol's `Shape`, a function of
`(λ, |x|)` fixed by the verifier.

**Classical verifier.** One classical function `vf` computes every verifier message: on the tuple
`(1^λ, x, r, 1^i, a_1, …, a_{i−1})` it returns `q_i` (`i < ℓ`), and on
`(1^λ, x, r, 1^ℓ, a_1, …, a_ℓ)` its first bit is the verdict (`1` = accept). The verifier is PPT when
`vf` is polynomial-time computable (its input contains `1^λ` and `x`) and the shape is polynomially
bounded.

**Quantum prover.** A prover strategy for one `(λ, x)` has a memory of `mem` qubits laid out as:
the query registers (round `i`, bit `j` on wire `i·qlen + j`), then the answer registers (round `i`,
bit `j` on wire `ℓ·qlen + i·alen + j`), then the input region (from wire `ℓ·(qlen + alen)`), then
workspace; everything outside the input starts in `|0⟩`. In round `i` the query is XOR-ed into its
query register, the round's program is run, and the answer register of round `i` is measured in the
computational basis. A program is a list of segments: a gate sequence, or a bounded loop that repeats
a gate sequence, measuring a flag wire after each repetition and stopping when it reads `1` or after
`cap` repetitions (this is how expected-polynomial-time provers, such as the repair loop of
Appendix D, are written). Every measurement outcome (answers and loop outcomes) is recorded; the
residual state "conditioned on the protocol randomness and measurement outcomes" conditions on the
coins and on this whole record.

**Formalization Note** Measuring only at the end of a round and keeping all ancillas in memory is
the usual deferred-measurement normal form; a round of the form `P_i(q_i)` of Section 6.1 is the
program applied after XOR-ing `q_i` in. -/

/-- The message shape of an execution. -/
structure Shape where
  rounds : ℕ
  qlen : ℕ
  alen : ℕ
  coins : ℕ

/-- Wire of query bit `j` of round `i`. -/
def Shape.qWire (sh : Shape) (i j : ℕ) : ℕ := i * sh.qlen + j

/-- Wire of answer bit `j` of round `i`. -/
def Shape.aWire (sh : Shape) (i j : ℕ) : ℕ := sh.rounds * sh.qlen + i * sh.alen + j

/-- First wire of the prover's input region (all wires below it carry messages). -/
def Shape.inBase (sh : Shape) : ℕ := sh.rounds * (sh.qlen + sh.alen)

/-- A program segment on `m` wires: a gate sequence, or a bounded loop. -/
inductive Seg (G : GateSet) (m : ℕ) where
  | circ (gs : GateSeq G m)
  | loop (body : GateSeq G m) (flag : Fin m) (cap : ℕ)

variable {G : GateSet}

/-- The classical description of a segment (loop caps in binary). -/
def Seg.enc {m : ℕ} : Seg G m → Str
  | .circ gs => tup [[false], encSeq gs]
  | .loop b f c => tup [[true], encSeq b, encNat f.val, encBin c]

/-- Gate count of one pass of the segment. -/
def Seg.size {m : ℕ} : Seg G m → ℕ
  | .circ gs => gs.length
  | .loop b _ _ => b.length

/-- `true` for a plain gate sequence. -/
def Seg.isCirc {m : ℕ} : Seg G m → Bool
  | .circ _ => true
  | .loop _ _ _ => false

/-- The possible outcomes of a segment: `(0, false)` for a gate sequence; for a loop, `(j, true)`
(the flag read `1` after `j ∈ [1, cap]` repetitions) or `(cap, false)` (all `cap` flags read `0`). -/
def segOutcomes {m : ℕ} : Seg G m → Finset (ℕ × Bool)
  | .circ _ => {(0, false)}
  | .loop _ _ cap => (Finset.Icc 1 cap ×ˢ {true}) ∪ {(cap, false)}

/-- The Kraus operator of a segment for an outcome. -/
def segOp {m : ℕ} : Seg G m → ℕ × Bool → Matrix (Bits m) (Bits m) ℂ
  | .circ gs, _ => seqU gs
  | .loop B f _, (j, b) =>
      (if b then wireProj f true * seqU B else 1) * (wireProj f false * seqU B) ^ (if b then j - 1 else j)

/-- The gates executed by a segment for an outcome. -/
def segCost {m : ℕ} : Seg G m → ℕ × Bool → ℕ
  | .circ gs, _ => gs.length
  | .loop B _ _, (j, _) => j * B.length

/-- Outcome lists of a program. -/
def progOutcomes {m : ℕ} : List (Seg G m) → Finset (List (ℕ × Bool))
  | [] => {[]}
  | s :: ss => (segOutcomes s ×ˢ progOutcomes ss).image fun p => p.1 :: p.2

/-- Kraus operator of a program for an outcome list (first segment applied first). -/
def progOp {m : ℕ} : List (Seg G m) → List (ℕ × Bool) → Matrix (Bits m) (Bits m) ℂ
  | [], _ => 1
  | s :: ss, o :: os => progOp ss os * segOp s o
  | _ :: _, [] => 0

/-- Gates executed by a program for an outcome list. -/
def progCost {m : ℕ} : List (Seg G m) → List (ℕ × Bool) → ℕ
  | [], _ => 0
  | s :: ss, o :: os => segCost s o + progCost ss os
  | _ :: _, [] => 0

/-- The unitary of the plain gate sequences of a program (loops contribute the identity); this is
the round unitary of a strict polynomial-time prover. -/
def progU {m : ℕ} : List (Seg G m) → Matrix (Bits m) (Bits m) ℂ
  | [] => 1
  | .circ gs :: ss => progU ss * seqU gs
  | .loop _ _ _ :: ss => progU ss

/-- A prover strategy for one `(λ, x)`: memory size and one program per round. -/
structure Strategy (G : GateSet) (sh : Shape) where
  mem : ℕ
  prog : Fin sh.rounds → List (Seg G mem)

/-- The classical description of a strategy. -/
def Strategy.enc {sh : Shape} (S : Strategy G sh) : Str :=
  tup ([encNat S.mem] ++ (List.finRange sh.rounds).map fun i => tup ((S.prog i).map Seg.enc))

/-- Total gate count of a strategy (one pass of each segment). -/
def Strategy.size {sh : Shape} (S : Strategy G sh) : ℕ :=
  ∑ i, ((S.prog i).map Seg.size).sum

/-- A strategy whose programs are plain gate sequences (no loops): strict running time. -/
def Strategy.IsStrict {sh : Shape} (S : Strategy G sh) : Prop :=
  ∀ i, ∀ s ∈ S.prog i, s.isCirc = true

/-- The classical verifier: shape as a function of `(λ, |x|)`, and next-message/verdict function. -/
structure Verifier where
  shape : ℕ → ℕ → Shape
  vf : Str → Str

/-- The verifier's input `(1^λ, x, r, 1^i, a_1, …)`. -/
def vIn (l : ℕ) (x : Str) {c : ℕ} (r : Bits c) (i : ℕ) (ans : List Str) : Str :=
  tup ([unary l, x, strOf r, unary i] ++ ans)

/-- The shape of the executions of `V` on `(λ, x)`. -/
abbrev Verifier.sh (V : Verifier) (l : ℕ) (x : Str) : Shape := V.shape l x.length

/-- Query of round `i` given the coins and the earlier answers. -/
def Verifier.query (V : Verifier) (l : ℕ) (x : Str) (r : Bits (V.sh l x).coins) (i : ℕ)
    (ans : List Str) : Bits (V.sh l x).qlen :=
  bitsOf _ (V.vf (vIn l x r i ans))

/-- The verdict (`true` = accept) on the coins and all answers. -/
def Verifier.verdict (V : Verifier) (l : ℕ) (x : Str) (r : Bits (V.sh l x).coins)
    (ans : List Str) : Bool :=
  decide ((V.vf (vIn l x r (V.sh l x).rounds ans)).head? = some true)

/-- A record of one execution: per round, the loop outcomes and the answer. -/
abbrev Rec (sh : Shape) := Fin sh.rounds → List (ℕ × Bool) × Bits sh.alen

/-- Answers of the rounds before `i`, as strings. -/
def ansBefore {sh : Shape} (rec : Rec sh) (i : ℕ) : List Str :=
  ((List.finRange sh.rounds).filter fun j => j.val < i).map fun j => strOf (rec j).2

/-- All answers. -/
def allAns {sh : Shape} (rec : Rec sh) : List Str := ansBefore rec sh.rounds

/-- XOR of the query `q` into the query register of round `i`. -/
def xorQuery (sh : Shape) (m : ℕ) (i : ℕ) (q : Bits sh.qlen) : Matrix (Bits m) (Bits m) ℂ :=
  Matrix.of fun y y' => if y = (fun k => xor (y' k)
    (decide (∃ j : Fin sh.qlen, k.val = sh.qWire i j.val ∧ q j = true))) then 1 else 0

/-- Projector onto the answer register of round `i` holding `a`. -/
def ansProj (sh : Shape) (m : ℕ) (i : ℕ) (a : Bits sh.alen) : Matrix (Bits m) (Bits m) ℂ :=
  Matrix.diagonal fun y =>
    if ∀ j : Fin sh.alen, ∀ k : Fin m, k.val = sh.aWire i j.val → y k = a j then 1 else 0

/-- The admissible records of a strategy. -/
def recSet {sh : Shape} (S : Strategy G sh) : Finset (Rec sh) :=
  Fintype.piFinset fun i => progOutcomes (S.prog i) ×ˢ Finset.univ

/-- The Kraus operator of a whole execution with coins `r` and record `rec`. -/
def recOp (V : Verifier) (l : ℕ) (x : Str) (S : Strategy G (V.sh l x)) (r : Bits (V.sh l x).coins)
    (rec : Rec (V.sh l x)) : Matrix (Bits S.mem) (Bits S.mem) ℂ :=
  (List.finRange (V.sh l x).rounds).foldl
    (fun K (i : Fin (V.sh l x).rounds) => ansProj (V.sh l x) S.mem i.val (rec i).2 *
      progOp (S.prog i) (rec i).1 *
      xorQuery (V.sh l x) S.mem i.val (V.query l x r i.val (ansBefore rec i.val)) * K) 1

/-- The subnormalized joint state (memory ⊗ reference `R`) after an execution with coins `r` and
record `rec`, from the initial joint state `ρ`. -/
def outState (V : Verifier) (l : ℕ) (x : Str) (S : Strategy G (V.sh l x)) {R : Type} [Fintype R]
    [DecidableEq R] (ρ : Matrix (Bits S.mem × R) (Bits S.mem × R) ℂ) (r : Bits (V.sh l x).coins)
    (rec : Rec (V.sh l x)) : Matrix (Bits S.mem × R) (Bits S.mem × R) ℂ :=
  let K := recOp V l x S r rec ⊗ₖ (1 : Matrix R R ℂ)
  K * ρ * Kᴴ

open Classical in
/-- The probability, over uniform coins and the measurement outcomes, of an event `E` of
`(coins, record, conditional subnormalized state)`. -/
def probEv (V : Verifier) (l : ℕ) (x : Str) (S : Strategy G (V.sh l x)) {R : Type} [Fintype R]
    [DecidableEq R] (ρ : Matrix (Bits S.mem × R) (Bits S.mem × R) ℂ)
    (E : Bits (V.sh l x).coins → Rec (V.sh l x) → Matrix (Bits S.mem × R) (Bits S.mem × R) ℂ → Prop) :
    ℝ :=
  (1 / 2 ^ (V.sh l x).coins) * ∑ r, ∑ rec ∈ recSet S,
    if E r rec (outState V l x S ρ r rec) then (outState V l x S ρ r rec).trace.re else 0

/-- Acceptance probability `Pr[(P(ρ), V)(1^λ, x) = 1]`. -/
def accP (V : Verifier) (l : ℕ) (x : Str) (S : Strategy G (V.sh l x)) {R : Type} [Fintype R]
    [DecidableEq R] (ρ : Matrix (Bits S.mem × R) (Bits S.mem × R) ℂ) : ℝ :=
  probEv V l x S ρ fun r rec _ => V.verdict l x r (allAns rec) = true

/-- Expected number of gates executed by the prover. -/
def expCost (V : Verifier) (l : ℕ) (x : Str) (S : Strategy G (V.sh l x)) {R : Type} [Fintype R]
    [DecidableEq R] (ρ : Matrix (Bits S.mem × R) (Bits S.mem × R) ℂ) : ℝ :=
  (1 / 2 ^ (V.sh l x).coins) * ∑ r, ∑ rec ∈ recSet S,
    (∑ i, (progCost (S.prog i) (rec i).1 : ℝ)) * (outState V l x S ρ r rec).trace.re

/-- Embedding of a `k`-qubit register at wires `base, …, base+k−1` of an `m`-qubit memory, all other
wires `|0⟩`. -/
def placeEmbed (m base k : ℕ) : Matrix (Bits m) (Bits k) ℂ :=
  Matrix.of fun y w =>
    if ∀ u : Fin m, (∀ t : Fin k, u.val = base + t.val → y u = w t) ∧
        ((u.val < base ∨ base + k ≤ u.val) → y u = false) then 1 else 0

/-- The reduced state (with a reference `R`) of the wires `base, …, base+k−1` of an `m`-qubit memory:
the partial trace over all other wires. -/
def restrictWin (m base k : ℕ) {R : Type} [Fintype R]
    (ρ : Matrix (Bits m × R) (Bits m × R) ℂ) : Matrix (Bits k × R) (Bits k × R) ℂ :=
  Matrix.of fun p p' => ∑ y : Bits m, ∑ y' : Bits m,
    if (∀ u : Fin m, ∀ t : Fin k, u.val = base + t.val → y u = p.1 t ∧ y' u = p'.1 t) ∧
        (∀ u : Fin m, (u.val < base ∨ base + k ≤ u.val) → y u = y' u)
    then ρ (y, p.2) (y', p'.2) else 0

/-- The reduced state of a window of wires, without a reference. -/
def restrictWin0 (m base k : ℕ) (ρ : Matrix (Bits m) (Bits m) ℂ) : Matrix (Bits k) (Bits k) ℂ :=
  Matrix.of fun w w' => ∑ y : Bits m, ∑ y' : Bits m,
    if (∀ u : Fin m, ∀ t : Fin k, u.val = base + t.val → y u = w t ∧ y' u = w' t) ∧
        (∀ u : Fin m, (u.val < base ∨ base + k ≤ u.val) → y u = y' u)
    then ρ y y' else 0

/-- A protocol: verifier, honest prover, and the honest prover's input format: an input region of
`inLen` qubits, the witness register at offset `wOff` inside it, the rest of the region `|0⟩`. -/
structure Protocol (G : GateSet) where
  V : Verifier
  P : (l : ℕ) → (x : Str) → Strategy G (V.sh l x)
  inLen : ℕ → Str → ℕ
  wOff : ℕ → Str → ℕ

/-- The isometry placing a `k`-qubit witness at offset `off` of the honest input region. -/
def Protocol.wEmbed (Pc : Protocol G) (l : ℕ) (x : Str) (k : ℕ) :
    Matrix (Bits (Pc.P l x).mem) (Bits k) ℂ :=
  placeEmbed (Pc.P l x).mem ((Pc.V.sh l x).inBase + Pc.wOff l x) k

/-- The honest initial joint state for a joint pure input `ψ` on (witness register ⊗ reference). -/
def Protocol.initJoint (Pc : Protocol G) (l : ℕ) (x : Str) (k : ℕ) {R : Type} [Fintype R]
    [DecidableEq R] (ψ : Bits k × R → ℂ) :
    Matrix (Bits (Pc.P l x).mem × R) (Bits (Pc.P l x).mem × R) ℂ :=
  let J := Pc.wEmbed l x k ⊗ₖ (1 : Matrix R R ℂ)
  J * proj ψ * Jᴴ

/-- The honest initial state for a (possibly mixed) witness state `ρ` on `k` qubits. -/
def Protocol.initMixed (Pc : Protocol G) (l : ℕ) (x : Str) (k : ℕ) (ρ : Matrix (Bits k) (Bits k) ℂ) :
    Matrix (Bits (Pc.P l x).mem × Unit) (Bits (Pc.P l x).mem × Unit) ℂ :=
  let J := Pc.wEmbed l x k ⊗ₖ (1 : Matrix Unit Unit ℂ)
  J * (ρ ⊗ₖ (1 : Matrix Unit Unit ℂ)) * Jᴴ

/-- The residual joint state of the witness register and the reference after an execution with
coins `r` and record `rec`, normalized (the zero matrix when the record has probability zero). -/
def Protocol.residual (Pc : Protocol G) (l : ℕ) (x : Str) (k : ℕ) {R : Type} [Fintype R]
    [DecidableEq R] (σ : Matrix (Bits (Pc.P l x).mem × R) (Bits (Pc.P l x).mem × R) ℂ) :
    Matrix (Bits k × R) (Bits k × R) ℂ :=
  (σ.trace.re)⁻¹ • restrictWin (Pc.P l x).mem ((Pc.V.sh l x).inBase + Pc.wOff l x) k σ

/-- A **QPT cheating prover**: a family of strategies, one per `(λ, x)`, whose memory and total gate
count are bounded by one polynomial in `λ + |x|`, and whose programs are plain gate sequences.
**Formalization Note** The family may depend on `x` non-uniformly; every computational guarantee in
the paper is uniform over the allowed instances, and for such guarantees this class has the same
power as provers that read `x` as input (fix, for each `λ`, a worst instance). -/
def IsQPTProver (V : Verifier) (Ps : (l : ℕ) → (x : Str) → Strategy G (V.sh l x)) : Prop :=
  ∃ p : Polynomial ℕ, ∀ l x, (Ps l x).mem ≤ p.eval (l + x.length) ∧
    (Ps l x).size ≤ p.eval (l + x.length) ∧ (Ps l x).IsStrict

/-! ## Extractors with coherent access to the prover's round unitaries -/

/-- An extractor operation on the prover's memory (`m` wires) and the extractor's own wires: a gate
(allowed only on the message wires of the prover and on the extractor's own wires), a call of the
prover's round-`i` unitary (`inv = true`: its inverse) on the prover's memory, or a
computational-basis measurement of one wire. -/
inductive XOp (G : GateSet) (w : ℕ) where
  | gate (g : Σ i : Fin G.k, Fin (G.arity i) ↪ Fin w)
  | call (i : ℕ) (inv : Bool)
  | meas (k : Fin w)

/-- One run of an extractor for a prover memory of `m` wires: own workspace `e` wires (initialized
to `|0⟩`), the operation list, and the output register: a success flag on own wire `outBase`
followed by the extracted register. -/
structure XRun (G : GateSet) (m : ℕ) where
  e : ℕ
  ops : List (XOp G (m + e))
  outBase : ℕ

/-- The classical description of an extractor run. -/
def XRun.enc {m : ℕ} (X : XRun G m) : Str :=
  tup ([encNat X.e, encNat X.outBase] ++ X.ops.map fun
    | .gate g => tup [[false, false], encGate g]
    | .call i b => tup [[false, true], encNat i, [b]]
    | .meas k => tup [[true, false], encNat k.val])

/-- Number of measurements of an operation list. -/
def numMeas {w : ℕ} (ops : List (XOp G w)) : ℕ :=
  (ops.filter fun o => match o with | .meas _ => true | _ => false).length

/-- An operator on the prover's `m` wires, extended by the identity on `e` further wires. -/
def liftL {m : ℕ} (e : ℕ) (U : Matrix (Bits m) (Bits m) ℂ) : Matrix (Bits (m + e)) (Bits (m + e)) ℂ :=
  kronBits U 1

/-- The Kraus operator of an operation list for a string of measurement outcomes `o`, where `call`
applies `U i` (or its adjoint). -/
def xopsOp {m e : ℕ} (U : ℕ → Matrix (Bits m) (Bits m) ℂ) (ops : List (XOp G (m + e)))
    (o : Bits (numMeas ops)) : Matrix (Bits (m + e)) (Bits (m + e)) ℂ :=
  (ops.foldl (fun (acc : Matrix (Bits (m + e)) (Bits (m + e)) ℂ × ℕ) op =>
    match op with
    | .gate g => (gateMat g * acc.1, acc.2)
    | .call i inv => ((if inv then (liftL e (U i))ᴴ else liftL e (U i)) * acc.1, acc.2)
    | .meas k => (wireProj k (if h : acc.2 < numMeas ops then o ⟨acc.2, h⟩ else false) * acc.1,
        acc.2 + 1)) (1, 0)).1

/-- An extractor: for each `(λ, x)` and prover memory size `m`, a run. -/
abbrev Extractor (G : GateSet) := (l : ℕ) → (x : Str) → (m : ℕ) → XRun G m

/-- A **QPT extractor** with coherent access to the prover's round unitaries and their inverses:
generated uniformly in polynomial time from `(1^λ, x, 1^m)`, and its gates act only on the prover's
message wires (below `inBase`) and on its own wires. It receives one copy of the prover's initial
state (its "private advice"); it never touches the prover's other wires except through the round
unitaries. -/
def IsQPTExtractor (V : Verifier) (E : Extractor G) : Prop :=
  IsUniform (fun s : Σ m, XRun G m => tup [encNat s.1, s.2.enc])
    (fun s => ⟨unaryVal (comp s 2), E (unaryVal (comp s 0)) (comp s 1) (unaryVal (comp s 2))⟩) ∧
  ∀ l x m, ∀ op ∈ (E l x m).ops, ∀ g, op = .gate g →
    ∀ j, (g.2 j).val < (V.sh l x).inBase ∨ m ≤ (g.2 j).val

/-- A **relation** for knowledge: on `(λ, x)`, a register of `len λ x` qubits and the accepting
effect of the relation's binary measurement on it. -/
structure Relation where
  len : ℕ → Str → ℕ
  acc : (l : ℕ) → (x : Str) → Matrix (Bits (len l x)) (Bits (len l x)) ℂ

/-- `p_ext`: the probability that the extractor, run with the prover `S` whose initial state is `ρ`,
succeeds (flag `1`) and the relation accepts the extracted register; failure counts as rejection. -/
def pExt (V : Verifier) (E : Extractor G) (Rl : Relation) (l : ℕ) (x : Str)
    (S : Strategy G (V.sh l x)) (ρ : Matrix (Bits S.mem) (Bits S.mem) ℂ) : ℝ :=
  let X := E l x S.mem
  let ρ0 := kronBits ρ (proj (ket (zeros X.e)))
  ∑ o : Bits (numMeas X.ops),
    accProb (kronBits (proj (ket fun _ : Fin 1 => true)) (Rl.acc l x))
      (restrictWin0 (S.mem + X.e) (S.mem + X.outBase) (1 + Rl.len l x)
        (xopsOp (fun i => if h : i < (V.sh l x).rounds then progU (S.prog ⟨i, h⟩) else 1) X.ops o *
          ρ0 * (xopsOp (fun i => if h : i < (V.sh l x).rounds then progU (S.prog ⟨i, h⟩) else 1)
            X.ops o)ᴴ))

/-! ## QMA (Definition 4) -/

/-- A promise problem `(L_yes, L_no)`. -/
structure PromiseLang where
  yes : Set Str
  no : Set Str

/-- A QMA verifier family `{V_x}`: `V_x` acts on `wlen |x|` witness qubits (wires `0, …`) and
ancillas `|0⟩` (the other wires), applies a gate sequence, and accepts when wire `out x` reads `1`. -/
structure QMAVerifier (G : GateSet) where
  wlen : ℕ → ℕ
  width : Str → ℕ
  circ : (x : Str) → GateSeq G (width x)
  out : (x : Str) → Fin (width x)

/-- The witness acceptance operator `M_x = (I ⊗ ⟨0|) U† Π^{Accept} U (I ⊗ |0⟩)` of `V_x`
(Section 3.1, p. 14). -/
def QMAVerifier.M (Vq : QMAVerifier G) (x : Str) :
    Matrix (Bits (Vq.wlen x.length)) (Bits (Vq.wlen x.length)) ℂ :=
  let J := placeEmbed (Vq.width x) 0 (Vq.wlen x.length)
  Jᴴ * (seqU (Vq.circ x))ᴴ * wireProj (Vq.out x) true * seqU (Vq.circ x) * J

/-- **Definition 4** (p. 16, PDF 19): `{V_x}` decides `L ∈ QMA_{a,b}`: polynomial witness length;
efficiency (a polynomial-time classical algorithm writes the description of `V_x` from `x`);
completeness (every `x ∈ L_yes` has a witness `|w⟩` with `Pr[Accept ← V_x(|w⟩)] ≥ a(n)`); and strict
soundness (`Pr[Accept ← V_x(|ψ⟩)] < b(n)` for every `x ∈ L_no` and every state).
**Formalization Note** The efficiency clause uses a classical polynomial-time generator of the
circuit description (P-uniformity). -/
def QMAVerifier.Decides (Vq : QMAVerifier G) (L : PromiseLang) (a b : ℕ → ℝ) : Prop :=
  PolyBounded Vq.wlen ∧
  IsUniform (fun s : (Σ m, GateSeq G m × Fin m) => tup [encSeq s.2.1, encNat s.2.2.val])
    (fun x => ⟨Vq.width x, Vq.circ x, Vq.out x⟩) ∧
  (∀ x, Vq.wlen x.length ≤ Vq.width x) ∧
  (∀ x ∈ L.yes, ∃ w, IsUnitVec w ∧ a x.length ≤ expect (Vq.M x) w) ∧
  (∀ x ∈ L.no, ∀ ψ, IsUnitVec ψ → expect (Vq.M x) ψ < b x.length)

/-- `L ∈ QMA_{a,b}` (Definition 4) over the gate set `G`. -/
def InQMA (G : GateSet) (L : PromiseLang) (a b : ℕ → ℝ) : Prop :=
  ∃ Vq : QMAVerifier G, Vq.Decides L a b

/-- The relation decided by the QMA verifier: `R(1^λ, x, σ)` runs `V_x` on `σ`. -/
def QMAVerifier.rel (Vq : QMAVerifier G) : Relation where
  len _ x := Vq.wlen x.length
  acc _ x := Vq.M x

/-- **The relation `R_±` of Theorem 11** (p. 43): on an extracted bit `z` (first qubit) and state
`σ`, run `V_QMA` on `σ` if `z = 0` and the entrywise complex conjugate verifier `\overline{V_QMA}` if
`z = 1`; its accepting effect is `|0⟩⟨0| ⊗ M_x + |1⟩⟨1| ⊗ \overline{M_x}`. -/
def QMAVerifier.relPM (Vq : QMAVerifier G) : Relation where
  len _ x := 1 + Vq.wlen x.length
  acc _ x := kronBits (proj (ket fun _ : Fin 1 => false)) (Vq.M x) +
    kronBits (proj (ket fun _ : Fin 1 => true)) (conjEntry (Vq.M x))

end QCatCVQC


