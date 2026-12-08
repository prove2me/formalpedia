-- Prove2me | Definitions.hex_d8.hex_c1.Def_QLSSimOpt_QueryModel
-- name    : QLSSimOpt_QueryModel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:31.109891+00:00
-- url     : https://prove2.me/theorems/d8c1208d-8178-54c7-8f26-4f0ef7b4d25a
-- title:
--   Quantum query algorithms with intermediate measurements, heralded flags and run-wise query counts (§2.3, p. 8; Section 6, p. 25)
-- statement:
--   The algorithm model used by all three goals (§2.3, p. 8; Section 6, p. 25).
--
--   An algorithm on $N$ qubits (all initialized to $|0\rangle$) with an $n$-qubit output register is a finite tree whose nodes are:
--   * an **extra gate**: an arbitrary one- or two-qubit unitary on chosen distinct wires (exact rotations allowed);
--   * a **query** to an input oracle $o$ from a finite signature (acting on chosen wires): the oracle or its adjoint, uncontrolled or controlled by one further wire; each such call is **one** query to $o$;
--   * a **measurement** of one wire in the computational basis, whose outcome selects the subtree that follows;
--   * a **leaf**, carrying a classical flag and the output wires.
--
--   A run is a root-to-leaf path; its unnormalized final state is obtained by applying the gates and queries and projecting on the measurement outcomes, and its probability is the squared norm. `successProb` is the total probability of runs ending with flag `true`; `condOutput` is the sum over successful runs of the reduced density matrices on the output wires, divided by the success probability. `queries 𝒜 orc o` is the **largest number of calls to $o$ in any run of positive probability on the given oracles** — the paper's $Q_A(\mathcal A,I)$, $Q_b(\mathcal A,I)$ — and `maxGates` is the largest number of extra gates on any root-to-leaf path; `N` is the qubit count. Measurement-free `OracleCircuit`s (lists of instructions) count gates and queries the same way.
--
--   For the linear-system problem the signature has two oracles: the matrix oracle $U_A$ on $a+n$ wires (signal register first) and the vector oracle $U_b$ on $n$ wires; the output register is the $n$-qubit data register $D$ (`QLSAlg a n`, `QLSCircuit`, `qlsOrc`).
--
--   **Formalization Note** The published query-algorithm layers (`QAlgorithms.AdaptiveQueryAlg` for Boolean string oracles, retained query programs without intermediate measurements) do not have two unitary oracles with controlled/adjoint calls and run-wise counts on positive-probability runs, which Theorem 6.1 needs, so the model is defined here. Classical randomness is obtained by measuring a qubit in $|+\rangle$.
-- source:
--   Gao, Ji, Liu, Simultaneously Query-Optimal Quantum Linear-System Algorithm, arXiv:2609.33686v1, §2.3 and Section 6, p. 8, 25

import Mathlib
import Definitions.hex_34.hex_dd.Def_QLSSimOpt_Basic

/-!
# Quantum query algorithms with intermediate measurements; oracle circuits

Gao, Ji and Liu, arXiv:2609.33686v1: the resource conventions of §2.3 (p. 8), the output
conventions of Problem 2.2 (p. 6) and §2.3 (p. 8), and `Q_A(𝒜, I)`, `Q_b(𝒜, I)` of Section 6 (p. 25).

**Model.** An algorithm acts on `N` qubits (wires `Fin N`), all initialised to `|0⟩`. It is a finite
tree whose nodes are
* an **extra gate**: an arbitrary one- or two-qubit unitary on chosen wires (§2.3: "an extra gate is a
  one- or two-qubit gate outside the input-oracle calls, which allows exact rotations");
* a **query** to an input oracle `o` (from a finite signature `Ω`, oracle `o` acting on `arity o`
  chosen wires), to the oracle or its adjoint, uncontrolled or controlled by one further wire. Each
  such call is one query to `o` (§2.3: "a call to `U_A` or `U_A†` or their controlled version is one
  matrix query");
* a **measurement** of one wire in the computational basis; the outcome selects the subtree that
  follows (adaptivity, intermediate measurements, classical randomness);
* a **leaf** carrying a classical flag (success / failure, or the output bit) and the output wires
  (the register `D` on which the output is read).

A **run** is a root-to-leaf path; its (unnormalised) final state is obtained by applying the gates
and queries and projecting on the measurement outcomes, and its probability is the squared norm. The
success probability is the total probability of runs ending at a leaf with flag `true`; the
**conditional output** is the density matrix on the output wires obtained by tracing out the other
wires, summed over successful runs and divided by the success probability ("success is heralded by a
classical output flag; conditioned on that flag, the output state …", p. 8).

`queries 𝒜 orc o` is the largest number of calls to `o` in any run of positive probability on the
given oracles (Section 6: "the largest numbers of matrix and vector queries, respectively, in any run
on `I`"). `maxGates 𝒜` is the largest number of extra gates on any root-to-leaf path (independent of
the input), and `𝒜.N` the number of qubits.
-/

set_option autoImplicit false

namespace QLSSimOpt

open QAlgorithms Matrix
open scoped ComplexConjugate

/-! ### Applying operators to chosen wires -/

/-- The operator `V` (on `k` qubits) applied to the wires `w` of an `N`-qubit register (identity on
the other wires): `⟨x|V_w|x'⟩ = ⟨x∘w|V|x'∘w⟩` if `x` and `x'` agree outside `w`, else `0`. -/
noncomputable def applyOn {N k : ℕ} (w : Fin k ↪ Fin N) (V : Matrix (Qubits k) (Qubits k) ℂ) :
    Matrix (Qubits N) (Qubits N) ℂ := by
  classical
  exact Matrix.of fun x x' =>
    if ∀ i, i ∉ Set.range w → x i = x' i then V (x ∘ w) (x' ∘ w) else 0

/-- The operator `M` on `N` qubits controlled by wire `c`: `M` where wire `c` is `1`, the identity
where it is `0` (used with `M` not acting on wire `c`). -/
noncomputable def controlledOn {N : ℕ} (c : Fin N) (M : Matrix (Qubits N) (Qubits N) ℂ) :
    Matrix (Qubits N) (Qubits N) ℂ :=
  Matrix.of fun x x' =>
    if x c = true then M x x' else (1 : Matrix (Qubits N) (Qubits N) ℂ) x x'

/-- The projector `|v⟩⟨v|` on wire `w` (`v ∈ {0, 1}`), identity on the other wires. -/
noncomputable def wireProj {N : ℕ} (w : Fin N) (v : Bool) : Matrix (Qubits N) (Qubits N) ℂ :=
  Matrix.diagonal fun x => if x w = v then 1 else 0

/-! ### Instructions, programs and algorithms -/

/-- One instruction on `N` wires, for oracles indexed by `Ω` with `arity o` wires each. -/
inductive Instr (Ω : Type) (arity : Ω → ℕ) (N : ℕ) : Type
  /-- An extra gate: an arbitrary unitary on `k ∈ {1, 2}` distinct wires `w`. -/
  | gate (k : ℕ) (hk : k = 1 ∨ k = 2) (w : Fin k ↪ Fin N) (V : Matrix (Qubits k) (Qubits k) ℂ)
      (hV : V ∈ Matrix.unitaryGroup (Qubits k) ℂ)
  /-- A query to oracle `o` (its adjoint if `adj`), on the wires `w`, controlled by wire `c` if
  `ctrl = some c` (with `c` not among `w`). -/
  | query (o : Ω) (adj : Bool) (ctrl : Option (Fin N)) (w : Fin (arity o) ↪ Fin N)
      (hc : ∀ c ∈ ctrl, c ∉ Set.range w)

namespace Instr

variable {Ω : Type} {arity : Ω → ℕ} {N : ℕ}

/-- The matrix of an instruction, given the oracle unitaries `orc o`. -/
noncomputable def mat (orc : (o : Ω) → Matrix (Qubits (arity o)) (Qubits (arity o)) ℂ) :
    Instr Ω arity N → Matrix (Qubits N) (Qubits N) ℂ
  | gate _ _ w V _ => applyOn w V
  | query o adj ctrl w _ =>
      let V := if adj then (orc o)ᴴ else orc o
      match ctrl with
      | none => applyOn w V
      | some c => controlledOn c (applyOn w V)

/-- Number of extra gates of an instruction (`1` for a gate, `0` for a query). -/
def gateCount : Instr Ω arity N → ℕ
  | gate .. => 1
  | query .. => 0

/-- Number of queries to oracle `o` made by an instruction. -/
def queryCount [DecidableEq Ω] (o : Ω) : Instr Ω arity N → ℕ
  | gate .. => 0
  | query o' .. => if o' = o then 1 else 0

end Instr

/-- A program on `N` wires with an `n`-qubit output register: a finite tree of instructions and
single-wire computational-basis measurements, ending in leaves that carry a classical flag and the
output wires. -/
inductive QProg (Ω : Type) (arity : Ω → ℕ) (N n : ℕ) : Type
  | halt (flag : Bool) (out : Fin n ↪ Fin N)
  | step (i : Instr Ω arity N) (next : QProg Ω arity N n)
  | measure (w : Fin N) (if0 if1 : QProg Ω arity N n)

/-- The record of one run: its final flag, output wires, query counts, gate count and the
unnormalised final state (its squared norm is the probability of the run). -/
structure Run (Ω : Type) (N n : ℕ) where
  flag : Bool
  out : Fin n ↪ Fin N
  queries : Ω → ℕ
  gates : ℕ
  state : EuclideanSpace ℂ (Qubits N)

namespace QProg

variable {Ω : Type} [DecidableEq Ω] {arity : Ω → ℕ} {N n : ℕ}

/-- All runs (root-to-leaf paths) of a program started in the state `ψ`, with the oracles `orc`. -/
noncomputable def runs (orc : (o : Ω) → Matrix (Qubits (arity o)) (Qubits (arity o)) ℂ) :
    QProg Ω arity N n → EuclideanSpace ℂ (Qubits N) → List (Run Ω N n)
  | halt f out, ψ => [⟨f, out, fun _ => 0, 0, ψ⟩]
  | step i k, ψ =>
      (k.runs orc (act (i.mat orc) ψ)).map fun r =>
        { r with queries := fun o => i.queryCount o + r.queries o, gates := i.gateCount + r.gates }
  | measure w k0 k1, ψ =>
      k0.runs orc (act (wireProj w false) ψ) ++ k1.runs orc (act (wireProj w true) ψ)

/-- The largest number of extra gates on any root-to-leaf path (independent of the oracles). -/
def maxGates : QProg Ω arity N n → ℕ
  | halt .. => 0
  | step i k => i.gateCount + k.maxGates
  | measure _ k0 k1 => max k0.maxGates k1.maxGates

end QProg

/-- A quantum query algorithm with `n` output qubits: a number `N` of qubits and a program. -/
structure QueryAlg (Ω : Type) (arity : Ω → ℕ) (n : ℕ) where
  N : ℕ
  prog : QProg Ω arity N n

/-- The reduced (unnormalised) density matrix on the wires `out` of a vector on `N` qubits:
`ρ_{y y'} = Σ_{x : x∘out = y} ψ(x) conj ψ(x[out ↦ y'])` (partial trace over the other wires). -/
noncomputable def reducedOn {N n : ℕ} (out : Fin n ↪ Fin N) (ψ : EuclideanSpace ℂ (Qubits N)) :
    Matrix (Qubits n) (Qubits n) ℂ := by
  classical
  exact Matrix.of fun y y' =>
    ∑ x : Qubits N, if x ∘ out = y then ψ x * conj (ψ (Function.extend out y' x)) else 0

namespace QueryAlg

variable {Ω : Type} [DecidableEq Ω] {arity : Ω → ℕ} {n : ℕ}

/-- The runs of `𝒜` on the oracles `orc`, started in `|0^N⟩`. -/
noncomputable def runs (𝒜 : QueryAlg Ω arity n)
    (orc : (o : Ω) → Matrix (Qubits (arity o)) (Qubits (arity o)) ℂ) : List (Run Ω 𝒜.N n) :=
  𝒜.prog.runs orc (zeroKet 𝒜.N)

/-- The probability that `𝒜` ends with flag `f`. -/
noncomputable def flagProb (𝒜 : QueryAlg Ω arity n)
    (orc : (o : Ω) → Matrix (Qubits (arity o)) (Qubits (arity o)) ℂ) (f : Bool) : ℝ :=
  ((𝒜.runs orc).filter fun r => r.flag = f).map (fun r => ‖r.state‖ ^ 2) |>.sum

/-- The success probability: the probability of the flag `true` (heralded success). -/
noncomputable def successProb (𝒜 : QueryAlg Ω arity n)
    (orc : (o : Ω) → Matrix (Qubits (arity o)) (Qubits (arity o)) ℂ) : ℝ :=
  𝒜.flagProb orc true

/-- The conditional output state on the output register, given success: the sum over successful
runs of the reduced density matrices on their output wires, divided by the success probability. -/
noncomputable def condOutput (𝒜 : QueryAlg Ω arity n)
    (orc : (o : Ω) → Matrix (Qubits (arity o)) (Qubits (arity o)) ℂ) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  ((𝒜.successProb orc)⁻¹ : ℂ) •
    (((𝒜.runs orc).filter fun r => r.flag = true).map fun r => reducedOn r.out r.state).sum

/-- Section 6 (p. 25): the largest number of queries to oracle `o` in any run of positive
probability on the oracles `orc`. -/
noncomputable def queries (𝒜 : QueryAlg Ω arity n)
    (orc : (o : Ω) → Matrix (Qubits (arity o)) (Qubits (arity o)) ℂ) (o : Ω) : ℕ := by
  classical
  exact (((𝒜.runs orc).filter fun r => r.state ≠ 0).map fun r => r.queries o).foldr max 0

/-- The largest number of extra one- and two-qubit gates on any run. -/
def maxGates (𝒜 : QueryAlg Ω arity n) : ℕ := 𝒜.prog.maxGates

end QueryAlg

/-! ### Measurement-free oracle circuits -/

/-- An oracle circuit on `N` wires: a list of instructions, applied first to last. -/
abbrev OracleCircuit (Ω : Type) (arity : Ω → ℕ) (N : ℕ) := List (Instr Ω arity N)

namespace OracleCircuit

variable {Ω : Type} [DecidableEq Ω] {arity : Ω → ℕ} {N : ℕ}

/-- The unitary of the circuit (the first instruction acts first). -/
noncomputable def mat (c : OracleCircuit Ω arity N)
    (orc : (o : Ω) → Matrix (Qubits (arity o)) (Qubits (arity o)) ℂ) :
    Matrix (Qubits N) (Qubits N) ℂ :=
  ((c.map fun i => i.mat orc).reverse).prod

/-- Number of extra gates of the circuit. -/
def gates (c : OracleCircuit Ω arity N) : ℕ := (c.map Instr.gateCount).sum

/-- Number of queries to oracle `o` made by the circuit. -/
def queries (c : OracleCircuit Ω arity N) (o : Ω) : ℕ := (c.map (Instr.queryCount o)).sum

end OracleCircuit

/-! ### The two-oracle signature of the linear-system problem -/

/-- The two input oracles: the matrix oracle `U_A` and the vector oracle `U_b`. -/
inductive QLSOracle
  | mat
  | vec
  deriving DecidableEq

/-- `U_A` acts on the `a` signal qubits followed by the `n` data qubits; `U_b` on the `n` data
qubits. -/
def qlsArity (a n : ℕ) : QLSOracle → ℕ
  | .mat => a + n
  | .vec => n

/-- Quantum query algorithms for the linear-system problem: oracles `U_A` (on `a + n` wires) and
`U_b` (on `n` wires), output on `n` qubits (the data register `D`). -/
abbrev QLSAlg (a n : ℕ) := QueryAlg QLSOracle (qlsArity a n) n

/-- Oracle circuits over `U_A` and `U_b` on `N` wires. -/
abbrev QLSCircuit (a n N : ℕ) := OracleCircuit QLSOracle (qlsArity a n) N

/-- The oracle family `(U_A, U_b)` (with `U_A` laid out on its `a + n` wires, signal first). -/
noncomputable def qlsOrc {a n : ℕ} (UA : Matrix (Qubits a × Qubits n) (Qubits a × Qubits n) ℂ)
    (Ub : Matrix (Qubits n) (Qubits n) ℂ) :
    (o : QLSOracle) → Matrix (Qubits (qlsArity a n o)) (Qubits (qlsArity a n o)) ℂ
  | .mat => toWires UA
  | .vec => Ub

/-! ### Sanity checks -/

/-- The trivial algorithm that halts at once with flag `true` succeeds with probability `1`. -/
example (a : ℕ) :
    (⟨0, .halt true ⟨Fin.elim0, fun x => Fin.elim0 x⟩⟩ : QLSAlg a 0).maxGates = 0 := rfl

end QLSSimOpt


