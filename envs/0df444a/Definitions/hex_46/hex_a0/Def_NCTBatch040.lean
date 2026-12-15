-- Prove2me | Definitions.hex_46.hex_a0.Def_NCTBatch040
-- name    : NCTBatch040
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:10:48.681359+00:00
-- url     : https://prove2.me/theorems/46a03697-42cd-539a-b080-f1b91b2af325
-- title:
--   Machine transitions and local tableau checks
-- statement:
--   A deterministic multitape machine has a finite transition rule. The local checks of a computation tableau compare neighbouring configurations. The encoded interpreter and its run relation provide the machine used in the reduction to Boolean constraints.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/TM/Interp/Reach.lean
--   Companion modules in the same revision include MIPRE.TM.MultiInput.Deterministic, MIPRE.TM.CookLevin.Local, MIPRE.TM.Interp.Machine.

import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Definitions.hex_26.hex_f0.Def_NCTBatch028
import Definitions.hex_94.hex_aa.Def_NCTSof01
import Definitions.hex_5c.hex_52.Def_NCTBatch030

/- MIPRE.TM.MultiInput.Deterministic -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# Deterministic multi-input multi-tape Turing machines

Defines deterministic Turing machines with `i` two-way read-only input tapes, `w` work
tapes and one write-only output tape — the machine model of MIP* = RE's normal form
verifiers (a decider is a 5-input Turing machine; blueprint `def:decider`).

This file generalizes the vendored CSLib development
(`MIPRE.Cslib.Computability.Machines.Turing.MultiTape.Deterministic`, upstream
`Turing.MultiTapeTM`) from one input tape to `i` of them, declaration for declaration and
under the same names; `Turing.MultiTapeTM` is exactly the case `i = 1` (the exact
correspondence is proved in `MIPRE.TM.MultiInput.OneInputEquiv`). All conventions are
inherited:

* tape symbols are `Option Symbol`, with `none` the blank symbol;
* each input head moves freely on its own input, clamped one cell beyond either end
  (`Turing.moveInputPos` is reused unchanged, one input tape at a time);
* the transition can optionally write and move on every work tape, and optionally emit one
  output symbol;
* halting is the absent successor state (`none`), and halted configurations are fixed
  points of `step`;
* space usage counts the work-tape cells visited by the heads; the input and output tapes
  are ignored for space.

Native multiple input tapes (rather than packing several inputs onto one tape by
concatenation) keep the paper's per-input time bounds honest: accessing one input never
costs time proportional to the lengths of the others. See
`planning/tm-infrastructure.md` (Milestone A) for the design record.

## Important declarations

* `MultiInputTM`: the machine
* `MultiInputTM.Cfg`: configurations, relative to the tuple of inputs
* `MultiInputTM.step`, `MultiInputTM.configs`: one step, and the step-indexed run
* `MultiInputTM.outputString`: the output emitted during the first `t` steps
* `MultiInputTM.spaceUsed`: the number of work-tape cells visited up to a step
* `MultiInputTM.TransitionRelation`: the relational view of `step`, tied to the iterated
  view by `relatesInSteps_iff_configs_eq`
* `MultiInputTM.haltsAtStep`, `MultiInputTM.halting_step_unique`: the exact halting step

The resource-bound packaging (`ComputesInTimeAndSpace`, `ComputesFunWithBounds`) is in
`MIPRE.TM.MultiInput.Complexity`.
-/

namespace Turing

open Relation

variable {i w : ℕ} {State Symbol : Type*}

/-- The output of the transition function of a multi-input Turing machine. -/
@[ext]
structure MultiInputTM.TransitionOut (i w : ℕ) (Symbol State : Type*) where
  /-- The movement (attempt) of each input head. -/
  inputMoves : Fin i → SignType
  /-- Actions on the work tapes: optionally a symbol to write and the head movement. -/
  workActions : Fin w → (Option (Option Symbol)) × SignType
  /-- An optional symbol to output. -/
  outS : Option Symbol
  /-- The successor state or `none` to halt. -/
  q' : Option State

/--
A deterministic Turing machine with `i` two-way read-only input tapes and `w` work tapes
over the alphabet `Option Symbol` (where `none` is the blank symbol). Note that it is not
required that `Symbol` or `State` are finite; finiteness enters only with the canonically
coded machines of `MIPRE.TM.Code`.
-/
structure MultiInputTM (i w : ℕ) (Symbol State : Type*) where
  /-- initial state -/
  q₀ : State
  /-- transition function, mapping a state, the tuple of symbols under the input heads and
  the tuple of symbols under the work heads to a movement for each input head, actions on
  the work tapes, optionally a symbol to output and the successor state -/
  tr (q : State) (inputs : Fin i → Option Symbol) (work : Fin w → Option Symbol) :
    MultiInputTM.TransitionOut i w Symbol State

namespace MultiInputTM

-- Input-head movement is shared verbatim with the vendored one-input model.
open MultiTapeTM (moveInputPos)

variable {tm : MultiInputTM i w Symbol State}

section Cfg

/-!
## Configurations

This section defines the configurations of a multi-input Turing machine, the step function
that lets the machine transition from one configuration to the next, the resulting
sequence of configurations and the initial configuration. Input-head movement reuses
`Turing.moveInputPos` from the vendored CSLib file, one input tape at a time.
-/

/--
The configurations of a multi-input Turing machine are relative to the tuple of inputs of
the machine and consist of:
- an `Option`al state (or `none` for the halting state),
- the position of each input head (shifted by one),
- the contents of the work tapes,
- the positions of the work tape heads.
-/
@[ext]
structure Cfg (i w : ℕ) (Symbol State : Type*) (input : Fin i → List Symbol) where
  /-- the state of the machine (or `none` for the halting state) -/
  state : Option State
  /-- the position of each input head, shifted by one -/
  inputPos : (j : Fin i) → Fin ((input j).length + 2)
  /-- the work tapes -/
  workTapes : Fin w → ℤ → Option Symbol
  /-- the positions of the heads on the work tapes -/
  workTapePos : Fin w → ℤ
deriving Inhabited

variable {input : Fin i → List Symbol}

/-- The symbol currently under the head of input tape `j`. -/
def Cfg.inputSymbol (cfg : Cfg i w Symbol State input) (j : Fin i) : Option Symbol :=
  if h₁ : cfg.inputPos j = 0 then none
  else if h₂ : cfg.inputPos j = (input j).length + 1 then none
  else (input j)[(cfg.inputPos j).val - 1]'(by grind)

@[simp]
lemma inputSymbolInner {cfg : Cfg i w Symbol State input} (j : Fin i) (p : ℕ)
    (h₁ : (cfg.inputPos j).val = 1 + p)
    (h₂ : p < (input j).length) :
    cfg.inputSymbol j = some (input j)[p] := by
  grind [Cfg.inputSymbol]

/-- The tuple of symbols under the input heads. -/
def Cfg.inputSymbols (cfg : Cfg i w Symbol State input) : Fin i → Option Symbol :=
  fun j => cfg.inputSymbol j

@[simp]
lemma Cfg.inputSymbols_apply (cfg : Cfg i w Symbol State input) (j : Fin i) :
    cfg.inputSymbols j = cfg.inputSymbol j := rfl

/-- The symbol read by work tape `d`. -/
def Cfg.workTapeSymbols (cfg : Cfg i w Symbol State input) (d : Fin w) : Option Symbol :=
  cfg.workTapes d (cfg.workTapePos d)

/-- The step function corresponding to a `MultiInputTM`. -/
def step (cfg : Cfg i w Symbol State input) : Cfg i w Symbol State input :=
  match cfg.state with
  -- in the halting state, we stay at the configuration
  | none => cfg
  | some q =>
    let {inputMoves, workActions, q', ..} := tm.tr q cfg.inputSymbols cfg.workTapeSymbols
    {
      state := q',
      inputPos j := moveInputPos (cfg.inputPos j) (inputMoves j),
      workTapes d := match (workActions d).1 with
        | none => cfg.workTapes d
        | some s => Function.update (cfg.workTapes d) (cfg.workTapePos d) s
      workTapePos d := (cfg.workTapePos d) + (workActions d).2
    }

/-- The symbol (optionally) output when executing one step starting from configuration
`cfg`. -/
def outputSymbol (cfg : Cfg i w Symbol State input) : Option Symbol :=
  match cfg.state with
  | none => none
  | some q => (tm.tr q cfg.inputSymbols cfg.workTapeSymbols).outS

/-- The initial configuration corresponding to a tuple of input strings. -/
@[simp]
def initCfg (input : Fin i → List Symbol) : Cfg i w Symbol State input :=
  ⟨some tm.q₀, fun _ => 1, fun _ _ => none, fun _ => 0⟩

@[simp]
lemma step_of_halt {cfg : Cfg i w Symbol State input} (h : cfg.state = none) :
    tm.step cfg = cfg := by
  unfold step
  rw [h]

/-- The sequence of configurations of the Turing machine starting from `cfg`.
If the Turing machine halts, it will stay at the halting configuration. -/
def configs (cfg : Cfg i w Symbol State input) (t : ℕ) : Cfg i w Symbol State input :=
  tm.step^[t] cfg

@[simp]
lemma configs_zero {cfg : Cfg i w Symbol State input} :
    tm.configs cfg 0 = cfg := by
  simp [configs]

lemma configs_succ_eq_step' {cfg : Cfg i w Symbol State input} {t : ℕ} :
    tm.configs cfg (t + 1) = tm.step (tm.configs cfg t) := by
  simp [configs, Function.iterate_succ_apply']

/-- Running `a + b` steps equals running `b` steps from the configuration reached after
`a`. -/
lemma configs_add (cfg : Cfg i w Symbol State input) (a b : ℕ) :
    tm.configs cfg (a + b) = tm.configs (tm.configs cfg a) b := by
  unfold configs
  rw [Nat.add_comm, Function.iterate_add_apply]

/-- The sequence of configurations from a halting state is constant. -/
@[simp]
lemma configs_of_halts (cfg : Cfg i w Symbol State input) (h : cfg.state = none) {n : ℕ} :
    tm.configs cfg n = cfg := by
  induction n with
  | zero => rfl
  | succ d ih =>
    rw [configs_succ_eq_step', ih, step_of_halt h]

@[simp]
lemma outputSymbol_of_halt {cfg : Cfg i w Symbol State input} (h_halt : cfg.state = none) :
    tm.outputSymbol cfg = none := by
  simp [outputSymbol, h_halt]

end Cfg

section Space

/-! ## Space usage -/

variable {input : Fin i → List Symbol}

/-- The set of positions visited by the head of work tape `d` in the computation starting
from configuration `cfg` up to step `t`. -/
def visitedByTapeHead (cfg : Cfg i w Symbol State input) (t : ℕ) (d : Fin w) : Finset ℤ :=
  (Finset.range (t + 1)).image fun t' => (tm.configs cfg t').workTapePos d

/--
The number of work tape cells touched by the head of tape `d` in the computation starting
from configuration `cfg` up to step `t`.
-/
def spaceUsedByTape (cfg : Cfg i w Symbol State input) (t : ℕ) (d : Fin w) : ℕ :=
  (tm.visitedByTapeHead cfg t d).card

/--
The number of work tape cells touched by a computation starting from configuration `cfg`
up to step `t`.
-/
def spaceUsed (cfg : Cfg i w Symbol State input) (t : ℕ) : ℕ :=
  ∑ d, tm.spaceUsedByTape cfg t d

/-- A machine without work tapes uses zero space. -/
@[simp]
lemma spaceUsed_zero_tapes_eq_zero (cfg : Cfg i w Symbol State input) (t : ℕ)
    (h_zero : w = 0) :
    tm.spaceUsed cfg t = 0 := by
  unfold spaceUsed
  subst h_zero
  simp

end Space

open Cfg

variable {input : Fin i → List Symbol}

/--
The `TransitionRelation` corresponding to a `MultiInputTM i w Symbol State` is defined by
the `step` function, which maps a configuration to its next configuration.
-/
@[scoped grind =]
def TransitionRelation (c₁ c₂ : Cfg i w Symbol State input) : Prop := tm.step c₁ = c₂

/-- The string output by the Turing machine `tm` starting in configuration `cfg₀`,
executing for `t` steps. It is the concatenation of the symbols (optionally) emitted at
each of the first `t` steps. -/
def outputString
    (tm : MultiInputTM i w Symbol State)
    (cfg₀ : Cfg i w Symbol State input) (t : ℕ) : List Symbol :=
  (List.range t).flatMap fun t' => (tm.outputSymbol (tm.configs cfg₀ t')).toList

/-- The output produced in `t + 1` steps is the output produced in `t` steps followed by
the symbol (optionally) emitted at step `t`. -/
lemma outputString_succ
    (tm : MultiInputTM i w Symbol State)
    (cfg : Cfg i w Symbol State input) (t : ℕ) :
    tm.outputString cfg (t + 1) =
      tm.outputString cfg t ++ (tm.outputSymbol (tm.configs cfg t)).toList := by
  simp [outputString, List.range_succ, List.flatMap_append]

/-- From a halting configuration, a machine does not output anything. -/
lemma outputString_halt
    (tm : MultiInputTM i w Symbol State)
    (cfg : Cfg i w Symbol State input)
    (h_halt : cfg.state = none)
    (t : ℕ) :
    tm.outputString cfg t = [] := by
  induction t with
  | zero => simp [outputString]
  | succ t ih => simp [outputString_succ, ih, h_halt]

lemma outputString_add_eq_append
    (tm : MultiInputTM i w Symbol State)
    (cfg : Cfg i w Symbol State input) (t₁ t₂ : ℕ) :
    tm.outputString cfg (t₁ + t₂) =
      tm.outputString cfg t₁ ++ tm.outputString (tm.configs cfg t₁) t₂ := by
  induction t₂ with
  | zero => simp [outputString]
  | succ t ih =>
    rw [show (t₁ + (t + 1)) = (t₁ + t) + 1 by omega]
    simp [outputString_succ, ih, configs, ← Function.iterate_add_apply, Nat.add_comm]

/-- The output does not change after the machine has halted. -/
lemma outputString_eq_of_halt
    (tm : MultiInputTM i w Symbol State)
    (cfg : Cfg i w Symbol State input) {τ t : ℕ} (hle : τ ≤ t)
    (hhalt : (tm.configs cfg τ).state = none) :
    tm.outputString cfg t = tm.outputString cfg τ := by
  conv_lhs => rw [← Nat.sub_add_cancel hle, Nat.add_comm]
  rw [outputString_add_eq_append, outputString_halt _ _ hhalt]
  simp

/-- This lemma translates between the relational notion and the iterated step notion. The
latter can be more convenient especially for deterministic machines as we have here. -/
@[scoped grind =]
lemma relatesInSteps_iff_configs_eq
    (tm : MultiInputTM i w Symbol State)
    (cfg₁ cfg₂ : Cfg i w Symbol State input)
    (t : ℕ) :
    RelatesInSteps tm.TransitionRelation cfg₁ cfg₂ t ↔ tm.configs cfg₁ t = cfg₂ := by
  unfold configs
  induction t generalizing cfg₁ cfg₂ with
  | zero => simp
  | succ t ih =>
    rw [RelatesInSteps.succ_iff, Function.iterate_succ_apply']
    constructor
    · grind
    · intro h_configs
      use tm.step^[t] cfg₁
      grind

/-- The Turing machine `tm` halts after exactly `t` steps on input tuple `input` if its
state is `none` at step `t` and non-`none` at step `t - 1`.
Note that every Turing machine has to perform at least one step to halt. -/
def haltsAtStep (tm : MultiInputTM i w Symbol State) (input : Fin i → List Symbol)
    (t : ℕ) : Bool :=
  (tm.configs (tm.initCfg input) t).state.isNone &&
  !(tm.configs (tm.initCfg input) (t - 1)).state.isNone

end MultiInputTM

end Turing

end

/- MIPRE.TM.CookLevin.Local -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/









section

/-!
# The local check of the Cook–Levin tableau

The window of the tableau at a step `t` and a choice of a position on every tape
(`planning/succinct-cook-levin.md`, S1; `answer_reduction.tex` `def:local-check-circuit`):
for each tape the five cells and heads around the position at time `t`, the cell and head
at the position at time `t + 1`, the states at `t` and `t + 1` and the emission flags of
the step. Five cells rather than the paper's three, because the input heads of the
repository's machine model clamp at both ends of the input (`Turing.moveInputPos`), and
deciding whether a head one cell off the center moves or stays needs the cell beyond it.

The window's bits are one-hot: one variable per cell and cell value, per state. A window
is *locally consistent* (`LocallyConsistent`) if it is the encoding of a local
configuration in which, wherever the local information suffices, the time-`t + 1` values are
the transition of the time-`t` ones: if every tape has its head in the central three cells
the whole transition is checked, including the state and the emission; a tape whose head is
not near the center keeps its cell and has no head at the center; a tape with two heads in
the window is accepted unconditionally, an invariant of the tableau excluding it. The
predicate `checkPred` on window bits is what the check circuit computes.
-/

namespace MIPRE.TM.CookLevin

open Turing

/-- The value of a tableau cell: a symbol, the blank, or the boundary marker. -/
inductive CellVal (Symbol : Type*) where
  | sym (s : Symbol)
  | blank
  | bdry
  deriving DecidableEq

instance {Symbol : Type*} [Fintype Symbol] [DecidableEq Symbol] : Fintype (CellVal Symbol) :=
  Fintype.ofEquiv (Option (Option Symbol))
    { toFun := fun o => match o with
        | some (some s) => .sym s
        | some none => .blank
        | none => .bdry
      invFun := fun v => match v with
        | .sym s => some (some s)
        | .blank => some none
        | .bdry => none
      left_inv := by rintro (_ | _ | _) <;> rfl
      right_inv := by rintro (_ | _ | _) <;> rfl }

namespace CellVal

variable {Symbol : Type*}

/-- The cell value of a tape symbol (`none` the blank). -/
def ofOpt : Option Symbol → CellVal Symbol
  | some s => sym s
  | none => blank

/-- The tape symbol of a non-boundary cell value (the boundary reads as blank). -/
def toOpt : CellVal Symbol → Option Symbol
  | sym s => some s
  | blank => none
  | bdry => none

@[simp] theorem toOpt_ofOpt (o : Option Symbol) : (ofOpt o).toOpt = o := by cases o <;> rfl

end CellVal

/-- The tapes: `i` input tapes and `w` work tapes. -/
abbrev Tape (i w : ℕ) := Fin i ⊕ Fin w

/-- The variables of a window: for each tape, the five cells and heads at offsets `0..4`
around the position at time `t`, the cell and head at the position at time `t + 1`; the
states at `t` and `t + 1`; the emission flags of the step. -/
inductive WinVar (i w : ℕ) (Symbol State : Type*) where
  | cellPre (d : Tape i w) (δ : Fin 5) (v : CellVal Symbol)
  | headPre (d : Tape i w) (δ : Fin 5)
  | cellPost (d : Tape i w) (v : CellVal Symbol)
  | headPost (d : Tape i w)
  | statePre (q : Option State)
  | statePost (q : Option State)
  | emitOne
  | emitBad
  deriving DecidableEq

instance {i w : ℕ} {Symbol State : Type*} [Fintype Symbol] [DecidableEq Symbol] [Fintype State]
    [DecidableEq State] : Fintype (WinVar i w Symbol State) :=
  derive_fintype% (WinVar i w Symbol State)

/-- A local configuration: the decoded content of a window. -/
structure LocalCfg (i w : ℕ) (Symbol State : Type*) where
  cellPre : Tape i w → Fin 5 → CellVal Symbol
  headPre : Tape i w → Fin 5 → Bool
  cellPost : Tape i w → CellVal Symbol
  headPost : Tape i w → Bool
  statePre : Option State
  statePost : Option State
  emitOne : Bool
  emitBad : Bool

namespace LocalCfg

variable {i w : ℕ} {Symbol State : Type*} [DecidableEq Symbol] [DecidableEq State]

/-- The one-hot bits of a local configuration. -/
def encode (L : LocalCfg i w Symbol State) : WinVar i w Symbol State → Bool
  | .cellPre d δ v => decide (L.cellPre d δ = v)
  | .headPre d δ => L.headPre d δ
  | .cellPost d v => decide (L.cellPost d = v)
  | .headPost d => L.headPost d
  | .statePre q => decide (L.statePre = q)
  | .statePost q => decide (L.statePost = q)
  | .emitOne => L.emitOne
  | .emitBad => L.emitBad

/-- The head of tape `d` is at offset `δ` and nowhere else in the window. -/
def HeadAt (L : LocalCfg i w Symbol State) (d : Tape i w) (δ : Fin 5) : Prop :=
  ∀ δ', L.headPre d δ' = decide (δ' = δ)

/-- Two heads of tape `d` in the window. -/
def TwoHeads (L : LocalCfg i w Symbol State) (d : Tape i w) : Prop :=
  ∃ δ δ', δ ≠ δ' ∧ L.headPre d δ = true ∧ L.headPre d δ' = true

/-- No head of tape `d` in the central three cells. -/
def HeadFar (L : LocalCfg i w Symbol State) (d : Tape i w) : Prop :=
  L.headPre d 1 = false ∧ L.headPre d 2 = false ∧ L.headPre d 3 = false

end LocalCfg

/-- The new offset of a head at offset `δ ∈ {1, 2, 3}` after a move `m`, on an input tape
(clamped: a move left from the first position, whose left neighbor is the boundary, and a
move right from the position after the input, a blank whose left neighbor is not the
boundary, stay) or a work tape (never clamped). -/
def newOffset {Symbol : Type*} [DecidableEq Symbol] (isInput : Bool)
    (cells : Fin 5 → CellVal Symbol) (δ : Fin 5) (m : SignType) : ℕ :=
  match m with
  | .zero => δ
  | .neg => if isInput ∧ cells ⟨(δ : ℕ) - 1, by omega⟩ = .bdry then δ else (δ : ℕ) - 1
  | .pos =>
    if isInput ∧ cells δ = .blank ∧ cells ⟨(δ : ℕ) - 1, by omega⟩ ≠ .bdry then δ else δ + 1

section Consistent

variable {i w : ℕ} {Symbol State : Type*} [DecidableEq Symbol] [DecidableEq State]
  (M : MultiInputTM i w Symbol State) (acc : Symbol)

/-- The full transition check, when every tape has its head at the offset `δ d` of the
central three cells: the time-`t + 1` values are those of the machine's transition. -/
def FullStep (L : LocalCfg i w Symbol State) (δ : Tape i w → Fin 5) : Prop :=
  match L.statePre with
  | none =>
    (∀ d, L.cellPost d = L.cellPre d 2) ∧ (∀ d, L.headPost d = L.headPre d 2) ∧
      L.statePost = none ∧ L.emitOne = false ∧ L.emitBad = false
  | some q =>
    (∀ d, L.cellPre d (δ d) ≠ .bdry) ∧
    let out := M.tr q (fun j => (L.cellPre (.inl j) (δ (.inl j))).toOpt)
      (fun j => (L.cellPre (.inr j) (δ (.inr j))).toOpt)
    (∀ j, L.cellPost (.inl j) = L.cellPre (.inl j) 2) ∧
    (∀ j, L.cellPost (.inr j) =
      if δ (.inr j) = 2 then
        match (out.workActions j).1 with
        | none => L.cellPre (.inr j) 2
        | some s => CellVal.ofOpt s
      else L.cellPre (.inr j) 2) ∧
    (∀ j, L.headPost (.inl j) =
      decide (newOffset true (L.cellPre (.inl j)) (δ (.inl j)) (out.inputMoves j) = 2)) ∧
    (∀ j, L.headPost (.inr j) =
      decide (newOffset false (L.cellPre (.inr j)) (δ (.inr j)) (out.workActions j).2 = 2)) ∧
    L.statePost = out.q' ∧
    L.emitOne = decide (out.outS = some acc) ∧
    L.emitBad = decide (out.outS ≠ none ∧ out.outS ≠ some acc)

/-- Local consistency of a decoded window. -/
def LocallyConsistent (L : LocalCfg i w Symbol State) : Prop :=
  (∃ d, L.TwoHeads d) ∨
  ((∀ d, L.HeadFar d → L.cellPost d = L.cellPre d 2 ∧ L.headPost d = false) ∧
    ((∃ δ : Tape i w → Fin 5, (∀ d, 1 ≤ (δ d : ℕ) ∧ (δ d : ℕ) ≤ 3 ∧ L.HeadAt d (δ d)) ∧
        FullStep M acc L δ) ∨
      ¬ ∀ d, ∃ δ : Fin 5, 1 ≤ (δ : ℕ) ∧ (δ : ℕ) ≤ 3 ∧ L.HeadAt d δ))

/-- The check predicate on window bits: the bits encode a locally consistent local
configuration. -/
def checkPred (win : WinVar i w Symbol State → Bool) : Prop :=
  ∃ L : LocalCfg i w Symbol State, L.encode = win ∧ LocallyConsistent M acc L

end Consistent

end MIPRE.TM.CookLevin

end

/- MIPRE.TM.Interp.Machine -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# The interpreter machine

`U` is the multi-input Turing machine interpreting the programs of `Instr.lean`: a state is
a program, a position in it and the phase of the instruction there (`Ctl`), and one step
executes one phase of the current instruction (`execInstr`), producing head moves, writes,
an optional output symbol and the next control: the same instruction in another phase,
the next instruction, a jump to the start of another program, or a halt.

The instructions' semantics, phase by phase, is documented on `execInstr`; their
specifications as reachability triples are in `Routines.lean`.
-/

namespace MIPRE.TM.Interp

open Turing

/-- The control of the machine: a program, a position, a phase. -/
structure Ctl where
  k : ProgId
  pc : Fin maxPc
  ph : Phase
  deriving DecidableEq, Fintype

/-- What an instruction phase does to the control. -/
inductive Next
  | stay (ph : Phase)
  | adv
  | jmp (k : ProgId)
  | halt

/-- The actions of one step: input head moves, work-tape writes and moves, the output, and
the next control. -/
structure Act where
  inMoves : IT → SignType := fun _ => 0
  works : WT → Option (Option Sym) × SignType := fun _ => (none, 0)
  out : Option Sym := none
  next : Next

namespace Act

/-- No moves, no writes, no output. -/
def base (n : Next) : Act := { next := n }

/-- Move the head of work tape `t`. -/
def mw (a : Act) (t : WT) (m : SignType) : Act :=
  { a with works := Function.update a.works t ((a.works t).1, m) }

/-- Write `s` (`none` the blank) on work tape `t`. -/
def ww (a : Act) (t : WT) (s : Option Sym) : Act :=
  { a with works := Function.update a.works t (some s, (a.works t).2) }

/-- Move the head of input tape `j`. -/
def mi (a : Act) (j : IT) (m : SignType) : Act :=
  { a with inMoves := Function.update a.inMoves j m }

/-- Emit `s`. -/
def emit (a : Act) (s : Sym) : Act := { a with out := some s }

end Act

open Act Phase

/-- The semantics of an instruction phase, given the symbols under the input heads `as`
and the work heads `bs`. -/
def execInstr (ins : Instr) (ph : Phase) (as : IT → Option Sym) (bs : WT → Option Sym) : Act :=
  match ins with
  | .copyTree src dst ch =>
    match ph with
    -- `p0`: one pending subtree.
    | p0 => (base (.stay p1)).ww CNT (some .one) |>.mw CNT 1
    -- `p1`: scan a bit; a `1` adds a pending subtree, a `0` removes one.
    | p1 =>
      match bs src with
      | some .one =>
        let a := (base (.stay (if ch then p4 else p1))).mw src 1 |>.ww CNT (some .one) |>.mw CNT 1
        let a := if ch then a.mw BUD (-1) else a
        match dst with
        | some d => a.ww d (some .one) |>.mw d 1
        | none => a
      | some .zero =>
        let a := (base (.stay p2)).mw src 1 |>.mw CNT (-1)
        let a := if ch then a.mw BUD (-1) else a
        match dst with
        | some d => a.ww d (some .zero) |>.mw d 1
        | none => a
      | _ => base .halt
    -- `p2`: after a `0`: pop the counter (and charge).
    | p2 =>
      if ch then
        match bs BUD with
        | some .one => (base (.stay p3)).ww CNT none |>.mw CNT (-1) |>.ww BUD none
        | _ => base .halt
      else (base (.stay p3)).ww CNT none |>.mw CNT (-1)
    -- `p3`: no pending subtree left: done; else continue.
    | p3 =>
      match bs CNT with
      | none => (base .adv).mw CNT 1
      | some _ => (base (.stay p1)).mw CNT 1
    -- `p4`: after a `1`, with charging: check the budget.
    | p4 =>
      match bs BUD with
      | some .one => (base (.stay p1)).ww BUD none
      | _ => base .halt
    | _ => base .halt
  | .copyUntil m src dst =>
    if bs src = m then base .adv
    else
      match bs src with
      | some s => (base (.stay p0)).ww dst (some s) |>.mw dst 1 |>.mw src 1
      | none => base .halt
  | .write t s => (base .adv).ww t (some s) |>.mw t 1
  | .move t dir => (base .adv).mw t (if dir then 1 else -1)
  | .rewind t =>
    match ph with
    -- `p0`: one left, unconditionally (the head may sit on the blank after the content).
    | p0 => (base (.stay p1)).mw t (-1)
    | _ =>
      match bs t with
      | none => (base .adv).mw t 1
      | some _ => (base (.stay p1)).mw t (-1)
  | .toEnd t =>
    match bs t with
    | none => base .adv
    | some _ => (base (.stay p0)).mw t 1
  | .eraseRight t =>
    match ph with
    -- `p0`: nothing to erase, or mark the start with `$` and go right.
    | p0 =>
      match bs t with
      | none => base .adv
      | some _ => (base (.stay p1)).ww t (some .fr) |>.mw t 1
    -- `p1`: erase rightwards to the blank, then turn back.
    | p1 =>
      match bs t with
      | none => (base (.stay p2)).mw t (-1)
      | some _ => (base (.stay p1)).ww t none |>.mw t 1
    -- `p2`: back over the blanks to the mark, erase it, done.
    | _ =>
      match bs t with
      | none => (base (.stay p2)).mw t (-1)
      | some .fr => (base .adv).ww t none
      | some _ => base .halt
  | .leftToMarker m t =>
    match ph with
    | p0 => (base (.stay p1)).mw t (-1)
    | _ =>
      match bs t with
      | none => (base .adv).mw t 1
      | some s => if s = m then (base .adv).mw t 1 else (base (.stay p1)).mw t (-1)
  | .popBack m t =>
    match ph with
    | p0 => (base (.stay p1)).mw t (-1)
    | p1 =>
      match bs t with
      | none => (base .adv).mw t 1
      | some _ => (base (.stay p2)).ww t none |>.mw t (-1)
    | _ =>
      match bs t with
      | none => (base .adv).mw t 1
      | some s => if s = m then (base .adv).mw t 1 else (base (.stay p2)).ww t none |>.mw t (-1)
  | .getEnv =>
    match ph with
    -- `p0`: onto the last separator.
    | p0 => (base (.stay p1)).mw E (-1)
    -- `p1`: on a separator: read a unit of the index.
    | p1 =>
      match bs E with
      | none => base (.stay p6)
      | some _ =>
        match bs C with
        | some .one => (base (.stay p2)).mw C 1 |>.mw E (-1)
        | some .zero => (base (.stay p4)).mw C 1 |>.mw E (-1)
        | _ => base .halt
    -- `p2`: past the unit's `0`.
    | p2 => (base (.stay p3)).mw C 1
    -- `p3`: left over the bits of an element to its separator.
    | p3 =>
      match bs E with
      | some .zero => (base (.stay p3)).mw E (-1)
      | some .one => (base (.stay p3)).mw E (-1)
      | some .sep => base (.stay p1)
      | none => base (.stay p6)
      | _ => base .halt
    -- `p4`: index consumed: left over the bits of the element to its start.
    | p4 =>
      match bs E with
      | some .zero => (base (.stay p4)).mw E (-1)
      | some .one => (base (.stay p4)).mw E (-1)
      | _ => (base (.stay p5)).mw E 1
    -- `p5`: copy the element to `X`.
    | p5 =>
      match bs E with
      | some .sep => base (.stay p8)
      | some s => (base (.stay p5)).ww X (some s) |>.mw X 1 |>.mw E 1
      | none => base .halt
    -- `p6`, `p7`: out of range: consume the rest of the index, then `nil` on `X`.
    | p6 =>
      match bs C with
      | some .one => (base (.stay p7)).mw C 1
      | some .zero => (base (.stay p9)).mw C 1 |>.ww X (some .zero) |>.mw X 1 |>.mw E 1
      | _ => base .halt
    | p7 => (base (.stay p6)).mw C 1
    -- `p8`, `p9`: the head of `E` back to the end.
    | _ =>
      match bs E with
      | none => base .adv
      | some _ => (base (.stay ph)).mw E 1
  | .charge two =>
    match ph with
    | p0 => (base (.stay p1)).mw BUD (-1)
    | p1 =>
      match bs BUD with
      | some .one =>
        if two then (base (.stay p2)).ww BUD none |>.mw BUD (-1) else (base .adv).ww BUD none
      | _ => base .halt
    | _ =>
      match bs BUD with
      | some .one => (base .adv).ww BUD none
      | _ => base .halt
  | .branch t s target => if bs t = s then base (.jmp target) else base .adv
  | .jump target => base (.jmp target)
  | .emit s => (base .adv).emit s
  | .halt => base .halt
  | .copyUnary j dst =>
    match as j with
    | none => base .adv
    | some _ => (base (.stay p0)).ww dst (some .one) |>.mw dst 1 |>.mi j 1
  | .copyInputBits j dst =>
    match as j with
    | none => base .adv
    | some s => (base (.stay p0)).ww dst (some s) |>.mw dst 1 |>.mi j 1
  | .buildAnswer j dst =>
    match ph with
    | p0 =>
      match as j with
      | none => (base .adv).ww dst (some .zero) |>.mw dst 1
      | some .zero => (base (.stay p1)).ww dst (some .one) |>.mw dst 1
      | some .one => (base (.stay p2)).ww dst (some .one) |>.mw dst 1
      | _ => base .halt
    | p1 => (base (.stay p0)).ww dst (some .zero) |>.mw dst 1 |>.mi j 1
    | p2 => (base (.stay p3)).ww dst (some .one) |>.mw dst 1
    | p3 => (base (.stay p4)).ww dst (some .zero) |>.mw dst 1
    | _ => (base (.stay p0)).ww dst (some .zero) |>.mw dst 1 |>.mi j 1
  | .checkLen j ref =>
    match as j with
    | none => base .adv
    | some _ =>
      match as ref with
      | none => base .halt
      | some _ => (base (.stay p0)).mi j 1 |>.mi ref 1
  | .rewindInput j =>
    match ph with
    | p0 => (base (.stay p1)).mi j (-1)
    | _ =>
      match as j with
      | none => base .adv
      | some _ => (base (.stay p1)).mi j (-1)
  | .moveInput j dir => (base .adv).mi j (if dir then 1 else -1)

/-- The instruction at a position of a program (`halt` past the end). -/
def instrAt (k : ProgId) (pc : Fin maxPc) : Instr := (prog k).getD pc .halt

/-- The control after a step. -/
def resolve (k : ProgId) (pc : Fin maxPc) : Next → Option Ctl
  | .stay ph => some ⟨k, pc, ph⟩
  | .adv => if h : pc.val + 1 < maxPc then some ⟨k, ⟨pc.val + 1, h⟩, p0⟩ else none
  | .jmp k' => some ⟨k', ⟨0, by decide⟩, p0⟩
  | .halt => none

/-- **The interpreter machine.** -/
def U : MultiInputTM 7 6 Sym Ctl where
  q₀ := ⟨.init, ⟨0, by decide⟩, p0⟩
  tr q as bs :=
    let a := execInstr (instrAt q.k q.pc) q.ph as bs
    { inputMoves := a.inMoves, workActions := a.works, outS := a.out, q' := resolve q.k q.pc a.next }

end MIPRE.TM.Interp

end

/- MIPRE.TM.Interp.Reach -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Runs of the interpreter

`Reach c n c' out`: from the configuration `c`, `n` steps of `U` lead to `c'`, emitting
`out`. It composes (`Reach.trans`), and a single step is the action of the current
instruction phase (`step_eq`, `applyAct`). The routine specifications (`Routines.lean`)
are reachability statements with step bounds.
-/

namespace MIPRE.TM.Interp

open Turing MultiInputTM
open MultiTapeTM (moveInputPos)

variable {input : Fin 7 → List Sym}

/-- Configurations of the interpreter on the inputs `input`. -/
abbrev Cfg (input : Fin 7 → List Sym) := MultiInputTM.Cfg 7 6 Sym Ctl input

/-- The configuration after the actions `a`, with the control `q'`. -/
def applyAct (a : Act) (q' : Option Ctl) (c : Cfg input) : Cfg input where
  state := q'
  inputPos j := moveInputPos (c.inputPos j) (a.inMoves j)
  workTapes d :=
    match (a.works d).1 with
    | none => c.workTapes d
    | some s => Function.update (c.workTapes d) (c.workTapePos d) s
  workTapePos d := c.workTapePos d + (a.works d).2

/-- The action of the current instruction phase. -/
def actOf (q : Ctl) (c : Cfg input) : Act :=
  execInstr (instrAt q.k q.pc) q.ph c.inputSymbols c.workTapeSymbols

/-- One step of `U` is the action of the current instruction phase. -/
theorem step_eq (c : Cfg input) {q : Ctl} (hq : c.state = some q) :
    U.step c = applyAct (actOf q c) (resolve q.k q.pc (actOf q c).next) c := by
  unfold step
  rw [hq]
  dsimp only [U, actOf, applyAct]
  refine Cfg.ext rfl rfl (funext fun d => ?_) rfl
  dsimp only
  rcases h : ((execInstr (instrAt q.k q.pc) q.ph c.inputSymbols c.workTapeSymbols).works d).1 with
    _ | s <;> rfl

theorem outputSymbol_eq (c : Cfg input) {q : Ctl} (hq : c.state = some q) :
    U.outputSymbol c = (actOf q c).out := by
  unfold outputSymbol
  rw [hq]
  rfl

/-- `n` steps from `c` lead to `c'`, emitting `out`. -/
def Reach (c : Cfg input) (n : ℕ) (c' : Cfg input) (out : List Sym) : Prop :=
  U.configs c n = c' ∧ U.outputString c n = out

namespace Reach

theorem refl (c : Cfg input) : Reach c 0 c [] := ⟨configs_zero, by simp [outputString]⟩

theorem trans {c c' c'' : Cfg input} {n m : ℕ} {out out' : List Sym} (h : Reach c n c' out)
    (h' : Reach c' m c'' out') : Reach c (n + m) c'' (out ++ out') := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  refine ⟨?_, ?_⟩
  · rw [configs_add, h1, h1']
  · rw [outputString_add_eq_append, h1, h2, h2']

theorem single (c : Cfg input) : Reach c 1 (U.step c) (U.outputSymbol c).toList := by
  refine ⟨configs_succ_eq_step'.trans (by simp), ?_⟩
  rw [outputString_succ, outputString, List.range_zero, List.flatMap_nil, List.nil_append,
    configs_zero]

theorem cast_n {c c' : Cfg input} {n n' : ℕ} {out : List Sym} (h : Reach c n c' out)
    (e : n = n') : Reach c n' c' out := e ▸ h

theorem cast_out {c c' : Cfg input} {n : ℕ} {out out' : List Sym} (h : Reach c n c' out)
    (e : out = out') : Reach c n c' out' := e ▸ h

end Reach

/-- Halting silently: the state is `none` after `n` steps, and nothing was emitted. -/
def HaltsIn (c : Cfg input) (n : ℕ) : Prop :=
  (U.configs c n).state = none ∧ U.outputString c n = []

theorem HaltsIn.of_reach {c c' : Cfg input} {n : ℕ} (h : Reach c n c' [])
    (h' : c'.state = none) : HaltsIn c n := by
  unfold HaltsIn; rw [h.1]; exact ⟨h', h.2⟩

theorem HaltsIn.mono {c : Cfg input} {n m : ℕ} (h : HaltsIn c n) (hnm : n ≤ m) : HaltsIn c m := by
  unfold HaltsIn at *
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [configs_add, configs_of_halts _ h.1, outputString_add_eq_append, h.2,
    outputString_halt _ _ h.1]
  exact ⟨h.1, rfl⟩

/-- A silent run followed by a silent halt. -/
theorem HaltsIn.after {c c' : Cfg input} {n m : ℕ} (h : Reach c n c' []) (h' : HaltsIn c' m) :
    HaltsIn c (n + m) := by
  unfold HaltsIn at *
  rw [configs_add, outputString_add_eq_append, h.1, h.2, h'.2]
  exact ⟨h'.1, rfl⟩

/-! ## Reading and writing under `applyAct` -/

section Apply

variable (a : Act) (q' : Option Ctl) (c : Cfg input)

@[simp] theorem applyAct_state : (applyAct a q' c).state = q' := rfl

@[simp] theorem applyAct_inputPos (j : IT) :
    (applyAct a q' c).inputPos j = moveInputPos (c.inputPos j) (a.inMoves j) := rfl

@[simp] theorem applyAct_workTapePos (d : WT) :
    (applyAct a q' c).workTapePos d = c.workTapePos d + (a.works d).2 := rfl

theorem applyAct_workTapes_of_none (d : WT) (h : (a.works d).1 = none) :
    (applyAct a q' c).workTapes d = c.workTapes d := by
  simp [applyAct, h]

theorem applyAct_workTapes_of_some (d : WT) {s : Option Sym} (h : (a.works d).1 = some s) :
    (applyAct a q' c).workTapes d = Function.update (c.workTapes d) (c.workTapePos d) s := by
  simp [applyAct, h]

end Apply

/-! ## Evaluating actions -/

namespace Act

@[simp] theorem base_inMoves (n : Next) (j : IT) : (base n).inMoves j = 0 := rfl
@[simp] theorem base_works (n : Next) (d : WT) : (base n).works d = (none, 0) := rfl
@[simp] theorem base_out (n : Next) : (base n).out = none := rfl
@[simp] theorem base_next (n : Next) : (base n).next = n := rfl

@[simp] theorem mw_next (a : Act) (t : WT) (m : SignType) : (a.mw t m).next = a.next := rfl
@[simp] theorem ww_next (a : Act) (t : WT) (s : Option Sym) : (a.ww t s).next = a.next := rfl
@[simp] theorem mi_next (a : Act) (j : IT) (m : SignType) : (a.mi j m).next = a.next := rfl
@[simp] theorem emit_next (a : Act) (s : Sym) : (a.emit s).next = a.next := rfl

@[simp] theorem mw_out (a : Act) (t : WT) (m : SignType) : (a.mw t m).out = a.out := rfl
@[simp] theorem ww_out (a : Act) (t : WT) (s : Option Sym) : (a.ww t s).out = a.out := rfl
@[simp] theorem mi_out (a : Act) (j : IT) (m : SignType) : (a.mi j m).out = a.out := rfl
@[simp] theorem emit_out (a : Act) (s : Sym) : (a.emit s).out = some s := rfl

@[simp] theorem mw_inMoves (a : Act) (t : WT) (m : SignType) : (a.mw t m).inMoves = a.inMoves := rfl
@[simp] theorem ww_inMoves (a : Act) (t : WT) (s : Option Sym) : (a.ww t s).inMoves = a.inMoves := rfl
@[simp] theorem emit_inMoves (a : Act) (s : Sym) : (a.emit s).inMoves = a.inMoves := rfl
@[simp] theorem mi_inMoves (a : Act) (j : IT) (m : SignType) :
    (a.mi j m).inMoves = Function.update a.inMoves j m := rfl

@[simp] theorem mi_works (a : Act) (j : IT) (m : SignType) : (a.mi j m).works = a.works := rfl
@[simp] theorem emit_works (a : Act) (s : Sym) : (a.emit s).works = a.works := rfl

@[simp] theorem mw_works_self (a : Act) (t : WT) (m : SignType) :
    (a.mw t m).works t = ((a.works t).1, m) := by simp [mw]

theorem mw_works_of_ne (a : Act) {t t' : WT} (h : t' ≠ t) (m : SignType) :
    (a.mw t m).works t' = a.works t' := by simp [mw, Function.update_of_ne h]

@[simp] theorem ww_works_self (a : Act) (t : WT) (s : Option Sym) :
    (a.ww t s).works t = (some s, (a.works t).2) := by simp [ww]

theorem ww_works_of_ne (a : Act) {t t' : WT} (h : t' ≠ t) (s : Option Sym) :
    (a.ww t s).works t' = a.works t' := by simp [ww, Function.update_of_ne h]

end Act

end MIPRE.TM.Interp

end


