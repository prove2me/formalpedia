-- Prove2me | Definitions.hex_88.hex_b4.Def_CoupledMinMaxHardness_Complexity
-- name    : CoupledMinMaxHardness_Complexity
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:07:06.522137+00:00
-- url     : https://prove2.me/theorems/88b43f25-1c44-5c2e-93ba-81f53d8da49b
-- title:
--   Appendix A — binary codes, well-behaved algebraic circuits, PPAD membership and PPAD-completeness
-- statement:
--   The Turing model of Appendix A (p. 24).
--
--   * Natural numbers are written in binary by the self-delimiting code $\mathrm{encNat}$ (each binary digit preceded by a $1$, then a $0$); integers carry a sign bit; a rational is its numerator and denominator as an irreducible fraction. Lists, rational vectors and rational matrices are written entry by entry after their length.
--   * An **algebraic circuit** is a list of gates in topological order and a list of output gates. A gate is an input coordinate, a rational constant, $a+b$, $a*b$, $\max(a,b)$ of two earlier gates, or $\times c$ (multiplication of an earlier gate by a rational $c$). It is evaluated in exact real arithmetic.
--   * A circuit is **valid with $k$ inputs and $m$ outputs** when every gate reads inputs $<k$ and earlier gates, it has exactly $m$ output gates, and it is **well-behaved** (footnote 11): every directed path to an output contains at most $\log_2 \mathrm{size}(C)$ multiplication gates $*$, where $\mathrm{size}(C)$ is the length of the code of $C$.
--   * $\mathrm{mkProblem}$ turns a family of finite objects with a promise and an answer relation into a search problem on bit strings (instances are codes of objects satisfying the promise).
--   * A search problem is **in PPAD** when it is total on its promise and reduces to End-of-the-Line by a polynomial-time search reduction (the published `QuasiStrictNE.PPAD`); it is **PPAD-complete** when moreover it is PPAD-hard (the published `CEPolytopeHard.PPADHard`: every problem of PPAD reduces to it).
--
--   **Formalization Note.** The paper lists the gates $\{+,*,\max,\times c\}$, calls the circuit a directed acyclic graph and also speaks of out-degree one and of a tree. The circuit here is a DAG (gates may be reused), as in the Fearnley et al. model the paper adopts, and has rational constant leaves, which the affine gradients of the reductions ($Dx+c$, p. 46) need. Polynomial time is that of the published Cook machines behind `CardinalMatching.SearchReduces`.
-- source:
--   arXiv:2411.03248v3, Appendix A, p. 24

import Mathlib
import Definitions.hex_e2.hex_72.Def_TetrisHard_Rows_Search
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces
import Definitions.hex_c3.hex_34.Def_QuasiStrictNE_PPAD
import Definitions.hex_5d.hex_08.Def_CEPolytopeHard_PPADHard

set_option autoImplicit false

namespace CoupledMinMaxHardness

/-! The Turing model of Bernasconi, Castiglioni, Celli and Farina, *Improved Hardness Results for
Min-Max Optimization with Coupled Constraints*, arXiv:2411.03248v3, Appendix A, p. 24: numbers are
written in binary (rationals as reduced fractions), functions are given by algebraic circuits, and
search problems are compared by polynomial-time reductions. Search problems are the published
`TetrisHard.Rows.SearchProblem` (a validity predicate encoding the promise and an answer relation on
bit strings), PPAD is the published `QuasiStrictNE.PPAD` (total search problems that reduce to
End-of-the-Line) and PPAD-hardness is the published `CEPolytopeHard.PPADHard` (every problem of PPAD
reduces to it by a polynomial-time Levin reduction `CardinalMatching.SearchReduces`). -/

/-- Self-delimiting binary code of a natural number: each binary digit (least significant first,
`Nat.bits`) preceded by `true`, then a terminating `false`. Its length is `2 ⌈log₂(n+1)⌉ + 1`. -/
def encNat (n : ℕ) : List Bool :=
  n.bits.flatMap (fun b => [true, b]) ++ [false]

/-- Code of an integer: a sign bit (`true` for negative) and the code of its absolute value. -/
def encInt (z : ℤ) : List Bool :=
  decide (z < 0) :: encNat z.natAbs

/-- Code of a rational number as an irreducible fraction (p. 24: "inputs are represented by
irreducible fractions"): numerator and denominator in binary (`q.num`, `q.den` are coprime). -/
def encRat (q : ℚ) : List Bool :=
  encInt q.num ++ encNat q.den

/-- Code of a list: its length followed by the codes of its entries. -/
def encList {α : Type} (f : α → List Bool) (l : List α) : List Bool :=
  encNat l.length ++ l.flatMap f

/-- Code of a rational vector of length `d`. -/
def encVec {d : ℕ} (v : Fin d → ℚ) : List Bool :=
  encList encRat (List.ofFn v)

/-- Code of a rational `m × n` matrix, row by row. -/
def encMat {m n : ℕ} (M : Fin m → Fin n → ℚ) : List Bool :=
  encList (fun r : Fin n → ℚ => encVec r) (List.ofFn M)

/-- The real point of a rational vector (answers are rational points, evaluated as real points). -/
def ratPt {d : ℕ} (v : Fin d → ℚ) : Fin d → ℝ :=
  fun i => (v i : ℝ)

/-- A gate of an algebraic circuit (p. 24: "each node represents one of the operations
{+, ∗, max, ×c} where for c ∈ ℚ the symbol ×c denotes the multiplication by some constant c").
Gate `j` of a circuit reads inputs and the values of the gates `0, …, j-1`.
* `input i`: the `i`-th input coordinate;
* `const q`: the rational constant `q`;
* `add a b`, `mul a b`, `max a b`: `+`, `∗` and `max` of two earlier gates;
* `scale q a`: multiplication `×q` of an earlier gate by the rational constant `q`. -/
inductive Gate where
  | input (i : ℕ)
  | const (q : ℚ)
  | add (a b : ℕ)
  | mul (a b : ℕ)
  | max (a b : ℕ)
  | scale (q : ℚ) (a : ℕ)

/-- An algebraic circuit: gates in topological order and the list of output gates. -/
structure ACircuit where
  gates : List Gate
  outputs : List ℕ

/-- The value of one gate on the real input `x`, given the values `vals` of the earlier gates (exact
real arithmetic). A reference to a missing gate reads `0`; validity excludes such references. -/
noncomputable def Gate.eval (x : ℕ → ℝ) (vals : List ℝ) : Gate → ℝ
  | .input i => x i
  | .const q => (q : ℝ)
  | .add a b => vals.getD a 0 + vals.getD b 0
  | .mul a b => vals.getD a 0 * vals.getD b 0
  | .max a b => Max.max (vals.getD a 0) (vals.getD b 0)
  | .scale q a => (q : ℝ) * vals.getD a 0

/-- The values of all gates of `C` on the real input `x`, in order. -/
noncomputable def ACircuit.values (C : ACircuit) (x : ℕ → ℝ) : List ℝ :=
  C.gates.foldl (fun vals g => vals ++ [g.eval x vals]) []

/-- The `k`-th output of `C` on the real input `x`. -/
noncomputable def ACircuit.eval (C : ACircuit) (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  (C.values x).getD (C.outputs.getD k 0) 0

/-- Gate `j` reads only inputs `< ins` and gates `< j`. -/
def Gate.WF (ins j : ℕ) : Gate → Prop
  | .input i => i < ins
  | .const _ => True
  | .add a b => a < j ∧ b < j
  | .mul a b => a < j ∧ b < j
  | .max a b => a < j ∧ b < j
  | .scale _ a => a < j

/-- The largest number of multiplication gates `∗` (not `×c`) on a directed path ending at a gate,
given the values `prior` for the earlier gates. -/
def Gate.mulDepth (prior : List ℕ) : Gate → ℕ
  | .input _ => 0
  | .const _ => 0
  | .add a b => Nat.max (prior.getD a 0) (prior.getD b 0)
  | .mul a b => Nat.max (prior.getD a 0) (prior.getD b 0) + 1
  | .max a b => Nat.max (prior.getD a 0) (prior.getD b 0)
  | .scale _ a => prior.getD a 0

/-- The multiplication depths of all gates of `C`, in order. -/
def ACircuit.mulDepths (C : ACircuit) : List ℕ :=
  C.gates.foldl (fun prior g => prior ++ [g.mulDepth prior]) []

/-- Binary code of a gate: a tag followed by the codes of its fields. -/
def encGate : Gate → List Bool
  | .input i => encNat 0 ++ encNat i
  | .const q => encNat 1 ++ encRat q
  | .add a b => encNat 2 ++ encNat a ++ encNat b
  | .mul a b => encNat 3 ++ encNat a ++ encNat b
  | .max a b => encNat 4 ++ encNat a ++ encNat b
  | .scale q a => encNat 5 ++ encRat q ++ encNat a

/-- Binary code of a circuit; its length is `size(C)`, the number of bits used to write down its
gates and constants (p. 24). -/
def encCircuit (C : ACircuit) : List Bool :=
  encList encGate C.gates ++ encList encNat C.outputs

/-- `C` is a **valid well-behaved circuit with `ins` inputs and `outs` outputs**: every gate reads
inputs `< ins` and earlier gates only, there are exactly `outs` outputs, each an existing gate, and
(p. 24, footnote 11, after Fearnley et al.) every directed path leading to an output contains at most
`log₂ size(C)` multiplication gates, written `2 ^ depth ≤ size(C)`. -/
def ACircuit.Valid (C : ACircuit) (ins outs : ℕ) : Prop :=
  (∀ j : Fin C.gates.length, (C.gates.get j).WF ins j.val) ∧
  C.outputs.length = outs ∧
  ∀ o ∈ C.outputs, o < C.gates.length ∧ 2 ^ (C.mulDepths.getD o 0) ≤ (encCircuit C).length

/-- The search problem whose instances are the codes `enc I` of the objects `I` satisfying the
promise `valid`, and whose answers on the code of `I` are the strings `t` with `ans I t`. -/
def mkProblem {ι : Type} (enc : ι → List Bool) (valid : ι → Prop) (ans : ι → List Bool → Prop) :
    TetrisHard.Rows.SearchProblem where
  valid s := ∃ I, enc I = s ∧ valid I
  answer s t := ∃ I, enc I = s ∧ valid I ∧ ans I t

/-- **Membership in PPAD** (p. 24: "The complexity class PPAD ⊆ TFNP consists of all problems which
can be reduced to the End-of-the-Line problem"): the problem is total on its promise and reduces to
End-of-the-Line by a polynomial-time search reduction (the published `QuasiStrictNE.PPAD`). -/
def InPPAD (S : TetrisHard.Rows.SearchProblem) : Prop :=
  S ∈ QuasiStrictNE.PPAD

/-- **PPAD-completeness**: membership in PPAD and PPAD-hardness (published
`CEPolytopeHard.PPADHard`). -/
def PPADComplete (S : TetrisHard.Rows.SearchProblem) : Prop :=
  InPPAD S ∧ CEPolytopeHard.PPADHard S

end CoupledMinMaxHardness


