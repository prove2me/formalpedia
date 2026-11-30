-- Prove2me | Definitions.hex_75.hex_5a.Def_Def_NonLengthBoundedRecoding
-- name    : Def_NonLengthBoundedRecoding
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T14:41:38.30686+00:00
-- url     : https://prove2.me/theorems/755a3e1c-474b-54df-9de2-d89a42219ada
-- title:
--   Finite-machine bounded-halting recoding
-- statement:
--   Def.lean explicitly encodes natural numbers as escaped Boolean tokens and machine tables as finite transition lists. It defines a deterministic Boolean-tape machine with blank false cells, finite represented tape, left/right moves, missing-transition halting, a bounded run from blank input, and a Boolean encoding of (machine code, unary time bound). The recoding emits 1 followed by the machine code exactly for bounded-halting inputs, and 0 otherwise. P and total polynomial time are stated using Mathlib's TM2ComputableInPolyTime; decidability uses TM2OutputsInTime. No oracle, axiom, or sorry occurs in Def.lean; the theorem remains open.
-- source:
--   P01:v2:20261129T014600Z:01; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4; research-archive/math-seats/live/2026-11-29/P02v220261129T013645Z01-P01v220261129T014600Z01.jsonl, event evidence_report.

import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.Encoding

namespace NonLengthBoundedRecoding

/-- A self-delimiting token for a natural number, over the actual Boolean
alphabet. -/
def encodeNatToken (n : ℕ) : List Bool :=
  (Computability.encodeNat n).flatMap (fun b => [true, b]) ++ [false]

def decodeNatToken : List Bool → Option (List Bool × List Bool)
  | [] => none
  | false :: rest => some ([], rest)
  | true :: b :: rest => do
      let (digits, suffix) ← decodeNatToken rest
      pure (b :: digits, suffix)
  | [true] => none

def decodeFieldsAux : ℕ → List Bool → Option (List ℕ)
  | 0, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, [] => some []
  | fuel + 1, input => do
      let (digits, suffix) ← decodeNatToken input
      let fields ← decodeFieldsAux fuel suffix
      pure (Computability.decodeNat digits :: fields)

def decodeFields (input : List Bool) : Option (List ℕ) :=
  decodeFieldsAux (input.length + 1) input

/-- A finite deterministic one-tape Turing machine over the Boolean tape
alphabet, with a one-sided tape whose left boundary is cell zero. A missing
table entry is a halting state. The final Boolean in a transition indicates a
right move; false indicates a left move. -/
structure Transition where
  state : ℕ
  read : Bool
  nextState : ℕ
  write : Bool
  moveRight : Bool
  deriving DecidableEq, Repr

structure FiniteTM where
  transitions : List Transition
  deriving DecidableEq, Repr
def decodeTransitions : List ℕ → Option (List Transition)
  | [] => some []
  | state :: read :: next :: write :: right :: rest => do
      let tail ← decodeTransitions rest
      pure (⟨state, read != 0, next, write != 0, right != 0⟩ :: tail)
  | _ => none

def decodeFiniteTM (code : List Bool) : Option FiniteTM := do
  let fields ← decodeFields code
  let transitions ← decodeTransitions fields
  pure ⟨transitions⟩

def encodeFiniteTM (machine : FiniteTM) : List Bool :=
  machine.transitions.flatMap fun tr =>
    [tr.state, if tr.read then 1 else 0, tr.nextState,
      if tr.write then 1 else 0, if tr.moveRight then 1 else 0].flatMap encodeNatToken

/-- A tape has a finite represented prefix; unrepresented cells are blank. -/
structure Configuration where
  state : ℕ
  tape : List Bool
  head : ℕ
  deriving DecidableEq, Repr

def tapeRead (tape : List Bool) (head : ℕ) : Bool := tape.getD head false

def tapeWrite (tape : List Bool) (head : ℕ) (value : Bool) : List Bool :=
  if head < tape.length then tape.set head value else tape ++ List.replicate (head - tape.length) false ++ [value]

def tmStep (machine : FiniteTM) (config : Configuration) : Configuration :=
  match machine.transitions.find? (fun tr =>
      tr.state == config.state && tr.read == tapeRead config.tape config.head) with
  | none => config
  | some tr =>
      let tape := tapeWrite config.tape config.head tr.write
      { state := tr.nextState
        tape := tape
        head := if tr.moveRight then config.head + 1 else config.head - 1 }

def isHalting (machine : FiniteTM) (config : Configuration) : Bool :=
  !(machine.transitions.any (fun tr =>
    tr.state == config.state && tr.read == tapeRead config.tape config.head))

def runTM : ℕ → FiniteTM → Configuration → Configuration
  | 0, _, config => config
  | n + 1, machine, config => runTM n machine (tmStep machine config)

def haltsWithin (machine : FiniteTM) (steps : ℕ) : Prop :=
  isHalting machine (runTM steps machine ⟨0, [], 0⟩) = true

/-- Input coding is a pair of a finite transition-table code and a unary
step bound, separated by a false bit. The unary field preserves the intended
polynomial-time universal simulation regime. -/
def encodePair (machineCode : List Bool) (steps : ℕ) : List Bool :=
  (machineCode.flatMap fun b => [true, b]) ++ [false] ++ List.replicate steps true

def decodePair (input : List Bool) : Option (List Bool × ℕ) :=
  let rec split : List Bool → List Bool → Option (List Bool × ℕ)
    | [], _ => none
    | false :: suffix, acc =>
        if suffix.all id then some (acc.reverse, suffix.length) else none
    | true :: bit :: suffix, acc => split suffix (bit :: acc)
    | [true], _ => none
  split input []

def boundedHaltingLanguage (input : List Bool) : Prop :=
  ∃ code steps machine, decodePair input = some (code, steps) ∧
    decodeFiniteTM code = some machine ∧ haltsWithin machine steps

/-- The recoding emits a leading 1 and the original finite machine code on
positive instances, and the one-bit string 0 otherwise. -/
def recoding (input : List Bool) : List Bool :=
  match decodePair input with
  | none => [false]
  | some (code, steps) =>
      match decodeFiniteTM code with
      | none => [false]
      | some machine =>
          if isHalting machine (runTM steps machine ⟨0, [], 0⟩) then
            true :: code else [false]

def positiveImage : Set (List Bool) := {y | ∃ x, boundedHaltingLanguage x ∧ recoding x = y}
def negativeImage : Set (List Bool) := {y | ∃ x, ¬ boundedHaltingLanguage x ∧ recoding x = y}

/-- Polynomial-time recognition uses the library's actual TM2 machine and
its polynomial-time computation semantics. -/
def InP (language : List Bool → Prop) : Prop :=
  ∃ decider : List Bool → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime
      (fun x : List Bool => x) Computability.encodeBool decider) ∧
    ∀ x, language x ↔ decider x = true

def TotalPolyTimeMap (f : List Bool → List Bool) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime
    (fun x : List Bool => x) (fun x : List Bool => x) f)

/-- Decidability is defined by a genuine finite TM2 which halts with the
correct Boolean answer on every Boolean-string input. -/
def DecidableByTM2 (language : List Bool → Prop) : Prop :=
  ∃ decider : List Bool → Bool,
    (∀ input, language input ↔ decider input = true) ∧
    ∃ machine : Turing.TM2ComputableAux Bool Bool,
      ∀ input : List Bool, ∃ steps : ℕ,
        Nonempty (Turing.TM2OutputsInTime machine.tm
          (input.map machine.inputAlphabet.invFun)
          (some [machine.outputAlphabet.invFun (decider input)]) steps)

/-- Open formal target: a concrete Boolean-string language is in P, a total
polynomial-time map separates the images of it and its complement, and its
positive image is not TM2-decidable. -/
def FullClaim : Prop :=
  InP boundedHaltingLanguage ∧ TotalPolyTimeMap recoding ∧
    Disjoint positiveImage negativeImage ∧ ¬ DecidableByTM2 (fun y => y ∈ positiveImage)


end NonLengthBoundedRecoding


