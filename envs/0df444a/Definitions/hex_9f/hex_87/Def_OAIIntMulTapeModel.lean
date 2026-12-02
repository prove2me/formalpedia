-- Prove2me | Definitions.hex_9f.hex_87.Def_OAIIntMulTapeModel
-- name    : OAIIntMulTapeModel
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T16:23:45.784167+00:00
-- url     : https://prove2.me/theorems/9f8743c8-e4a0-5764-9211-c3b68e63fdfc
-- title:
--   Deterministic multitape Turing machines with one-dimensional tapes, and binary values (OpenAI's integer-multiplication tape model)
-- statement:
--   The machine model of OpenAI's integer-multiplication comparator challenges (`NearSquareRootMultiplication` and `MultitapeWeakETH`, which both contain this text, identical up to whitespace and one docstring), in the namespace `OAI.Computability.IntegerMultiplication`. It is published once, on its own, so that statements about either challenge import the same model.
--
--   **Runs** (`Trace`). For a partial step function $\mathrm{step} : X \to \mathrm{Option}\,X$, `Trace step x n z` says that from $x$ exactly $n$ steps lead to $z$: each step is a defined value of `step`. It says nothing about whether `step` is defined at $z$; halting is stated separately as `step z = none`.
--
--   **Tapes** (`TM.Move`, `TM.Move.shift`, `TM.Tape`, `TM.Tape.apply`, `TM.Tape.absolute`, `TM.Tape.loaded`). A head move is left, stay or right, shifting by $-1$, $0$ or $+1$. A tape over the alphabet $A$ is a two-way infinite tape stored relative to its head: a head position `pos` $\in\mathbb Z$ and a view $\mathbb Z \to A$ whose value at $i$ is the cell at absolute position $\mathrm{pos}+i$, so the head reads `view 0`. `apply (a, m)` writes $a$ under the head and then moves by $m$. `absolute T i` is the cell at absolute position $i$. `loaded blank s` is the tape with its head at $0$ holding the list $s$ in cells $0, 1, \dots, |s|-1$ and `blank` everywhere else.
--
--   **Machines** (`TM.Config`, `TM.Rule`, `TM.advance`). A configuration is a state $q \in Q$ and one tape for each tape index $i \in I$. A machine is a partial rule $Q \to (I \to A) \to \mathrm{Option}(Q \times (I \to A \times \mathrm{Move}))$: from the state and the symbols under all heads it either halts (`none`) or gives the next state and, for each tape, a symbol to write and a move. `advance m` performs one step of $m$: all tapes are written and moved simultaneously. Nothing here requires $A$, $Q$ or $I$ to be finite; statements that use the model say so.
--
--   **Output** (`TM.whole`). `whole blank s T` says that the tape $T$, in absolute coordinates and whatever its head position, holds exactly $s$ in cells $0, \dots, |s|-1$ and `blank` everywhere else.
--
--   **Binary value** (`bitValue`). The value of a list of bits read with the first bit most significant: $\mathrm{bitValue}(b_1 \dots b_k) = \sum_i b_i 2^{k-i}$, and $0$ for the empty list.
--
--   Source: OpenAI's openai/math, result family 109, comparator challenge `lean/ComparatorChallenges/NearSquareRootMultiplication.lean` at commit 3344da5 (Apache License 2.0), the definitions in namespace `OAI.Computability.IntegerMultiplication` before the namespace `NearSquareRoot`, copied unchanged apart from the import, narrowed from all of Mathlib to three notation modules (every declaration elaborates to the same term). The model formalizes the "fixed finite-tape model" of OpenAI, [Integer multiplication below n log n](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Integer-multiplication-below-n-log-n-September-23-2026/paper.pdf) (September 23, 2026), Section 1 and Section 2, where "val(x)" is the value of a binary string "with the leftmost bit most significant" (p. 3).
-- source:
--   OpenAI, "Integer multiplication below n log n" (preprint, September 23, 2026), Section 1 and Section 2 (the machine model), p. 3, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Integer-multiplication-below-n-log-n-September-23-2026/paper.pdf; OpenAI Math Release, result family 109; comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/NearSquareRootMultiplication.lean, Apache License 2.0

import Mathlib.Tactic.TypeStar
import Mathlib.Data.Int.Notation
import Mathlib.Data.Nat.Notation

namespace OAI
namespace Computability

namespace IntegerMultiplication

/-- Exact n steps of a partial deterministic machine before consulting the next step. -/
inductive Trace {X : Type*} (step : X → Option X) : X → ℕ → X → Prop
  | nil (x) : Trace step x 0 x
  | cons {x y z n} : step x = some y → Trace step y n z → Trace step x (1+n) z

namespace TM

inductive Move
  | left
  | stay
  | right

namespace Move
def shift : Move → ℤ
  | left => -1
  | stay => 0
  | right => 1
end Move

/-- Tape seen relative to its head: position i is `pos + i` in absolute coordinates. -/
structure Tape (A : Type*) where
  pos : ℤ
  view : ℤ → A

namespace Tape
variable {A : Type*}

/-- Compute write followed by a move. -/
def apply (op : A × Move) (T : Tape A) : Tape A :=
  ⟨T.pos + op.2.shift,
    fun i => if i + op.2.shift = 0 then op.1 else T.view (i + op.2.shift)⟩

def absolute (T : Tape A) (i : ℤ) : A := T.view (i - T.pos)

def loaded (blank : A) (s : List A) : Tape A :=
  ⟨0, fun i => match i with
    | .ofNat n => s[n]?.getD blank
    | .negSucc _ => blank⟩

end Tape

variable {A Q I : Type}

structure Config (A Q I : Type) where
  pc : Q
  tape : I → Tape A

abbrev Rule (A Q I : Type) := Q → (I → A) → Option (Q × (I → A × Move))

def advance (m : Rule A Q I) (x : Config A Q I) : Option (Config A Q I) :=
  (m x.pc (fun i => (x.tape i).view 0)).map fun (q, o) =>
    ⟨q, fun i => (x.tape i).apply (o i)⟩

/-- Absolute tape contents after writing exactly s and otherwise blank (independent of
current head position). -/
def whole (blank : A) (s : List A) (T : Tape A) : Prop :=
  T.absolute = (Tape.loaded blank s).absolute

end TM

end IntegerMultiplication

namespace IntegerMultiplication
def bitValue (s : List Bool) : ℕ := s.foldl (fun v b => 2*v + b.toNat) 0

end IntegerMultiplication

end Computability
end OAI


