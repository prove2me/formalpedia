-- Prove2me | Definitions.hex_05.hex_99.Def_NCTBatch056
-- name    : NCTBatch056
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:13:12.323186+00:00
-- url     : https://prove2.me/theorems/05995bca-215a-586d-8363-a5cf63283091
-- title:
--   A locally consistent computation tableau
-- statement:
--   The rows of a tableau represent a multitape computation. Each window of an actual run satisfies the local consistency rule. This supplies witnesses for the Boolean test when the computation is accepting.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/TM/CookLevin/Correct.lean
--   Companion modules in the same revision include MIPRE.TM.CookLevin.Tableau, MIPRE.TM.CookLevin.Semantics.

import Definitions.hex_46.hex_a0.Def_NCTBatch040
import Definitions.hex_3f.hex_38.Def_NCTBatch047

/- MIPRE.TM.CookLevin.Tableau -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The Cook–Levin tableau of a multi-input machine

The 3SAT formula `tableau M s₀ s₁ S fixed chk` of a run of `S` steps of the machine `M`
(`planning/succinct-cook-levin.md`, S1; `answer_reduction.tex` `prop:standard-succinct-sat`):

* **Variables** (`TabVar`): for each time `t ≤ S`, tape and cell position, the one-hot cell
  values and the head bit; for each time the one-hot state; per step the emission flags
  `emitOne` (the accepting symbol `acc` is emitted) and `emitBad` (another symbol is), and
  per time the flag `emitted` (something was emitted before); and, per step and window, the
  gate variables of the check circuit `chk`.
* **Cells**: `2S + 7` positions per tape; cells `0, 1` and the last two hold the boundary
  marker. Input position value `k` of the machine (`0` the blank before the input, `1..L`
  the input, `L + 1` the blank after it) is cell `k + 2`; work-tape position `z ∈ ℤ` is
  cell `z + S + 3`, so that a head, which moves at most `S` cells, stays inside `2..2S+4`
  provided the inputs have length at most `2S + 1`.
* **Clauses**: the start rows (heads on their first cells, the start state, the fixed input
  tapes holding their strings, blank work tapes), the boundary rows (boundary cells and no
  heads there at every time), the free input tapes (a string over the two bit symbols `s₀`,
  `s₁` followed by blanks), the emission bookkeeping, the acceptance row (halted at time `S`,
  one emission, of `acc`), and at every step and window the circuit-to-3SAT clauses of `chk`
  on the window's variables. Windows are indexed by a center on every tape; the five cells
  of a window are the center and its two neighbors on each side.
* **The assignment of a run** (`runAssign`): the encodings of the configurations of the
  machine and the gate values of the check circuit on every window.

The check circuit is a parameter with its specification `IsCheckCircuit`: `chk.evalBits
(winBits win) = true ↔ checkPred M acc win`; the correctness of the tableau (`Correct.lean`)
is proved against the specification, and `S3` supplies the circuit.
-/

namespace MIPRE.TM.CookLevin

open Turing SAT

/-! ## Positions -/

/-- The number of cells of a tape of the tableau of `S` steps. -/
def numCells (S : ℕ) : ℕ := 2 * S + 7

/-- A cell position. -/
abbrev Pos (S : ℕ) := Fin (numCells S)

/-- A window center, offset by two: the window of center `c` covers the cells `c .. c + 4`,
its middle cell being `c + 2`. -/
abbrev Center (S : ℕ) := Fin (2 * S + 3)

/-- The cell at offset `δ` of the window of center `c`. -/
def cellIdx {S : ℕ} (c : Center S) (δ : Fin 5) : Pos S :=
  ⟨c + δ, by have := c.isLt; have := δ.isLt; unfold numCells; omega⟩

/-- The middle cell of a window. -/
def center {S : ℕ} (c : Center S) : Pos S := cellIdx c 2

/-- A boundary cell: the first two and the last two. -/
def Pos.IsBdry {S : ℕ} (p : Pos S) : Prop := (p : ℕ) < 2 ∨ numCells S ≤ (p : ℕ) + 2

instance {S : ℕ} (p : Pos S) : Decidable p.IsBdry := by unfold Pos.IsBdry; infer_instance

/-- The cell of a head at time `0`: an input head starts on the first symbol, position
value `1`, cell `3`; a work head at position `0`, cell `S + 3`. -/
def startCell {i w : ℕ} (S : ℕ) : Tape i w → Pos S
  | .inl _ => ⟨3, by unfold numCells; omega⟩
  | .inr _ => ⟨S + 3, by unfold numCells; omega⟩

/-- The value of cell `p` of an input tape holding `x`: the boundary marker on boundary
cells, the symbols of `x` on cells `3 .. |x| + 2`, blanks elsewhere. -/
def inputCellVal {Symbol : Type*} {S : ℕ} (x : List Symbol) (p : Pos S) : CellVal Symbol :=
  if p.IsBdry then .bdry
  else if h : 3 ≤ (p : ℕ) ∧ (p : ℕ) - 3 < x.length then .sym x[(p : ℕ) - 3] else .blank

/-- The value of cell `p` of a work tape at time `0`. -/
def workCellVal₀ {Symbol : Type*} {S : ℕ} (p : Pos S) : CellVal Symbol :=
  if p.IsBdry then .bdry else .blank

/-! ## Variables -/

/-- The variables of the tableau. -/
inductive TabVar (i w : ℕ) (Symbol State : Type*) (S G : ℕ) where
  | cell (t : Fin (S + 1)) (d : Tape i w) (p : Pos S) (v : CellVal Symbol)
  | head (t : Fin (S + 1)) (d : Tape i w) (p : Pos S)
  | state (t : Fin (S + 1)) (q : Option State)
  | emitOne (t : Fin S)
  | emitBad (t : Fin S)
  | emitted (t : Fin (S + 1))
  | aux (t : Fin S) (js : Tape i w → Center S) (g : Fin G)
  deriving DecidableEq

section Formula

variable {i w : ℕ} {Symbol State : Type*} [Fintype Symbol] [DecidableEq Symbol] [Fintype State]
  [DecidableEq State] {S G : ℕ}

/-- The tableau variable of a window variable, at step `t` and centers `js`. -/
def winVarOf (t : Fin S) (js : Tape i w → Center S) :
    WinVar i w Symbol State → TabVar i w Symbol State S G
  | .cellPre d δ v => .cell t.castSucc d (cellIdx (js d) δ) v
  | .headPre d δ => .head t.castSucc d (cellIdx (js d) δ)
  | .cellPost d v => .cell t.succ d (center (js d)) v
  | .headPost d => .head t.succ d (center (js d))
  | .statePre q => .state t.castSucc q
  | .statePost q => .state t.succ q
  | .emitOne => .emitOne t
  | .emitBad => .emitBad t

/-- The number of window variables: the number of inputs of a check circuit. -/
abbrev winCard (i w : ℕ) (Symbol State : Type*) [Fintype Symbol] [DecidableEq Symbol]
    [Fintype State] [DecidableEq State] : ℕ :=
  Fintype.card (WinVar i w Symbol State)

/-- The bits of a window, in the canonical order. -/
noncomputable def winBits (win : WinVar i w Symbol State → Bool) : List Bool :=
  List.ofFn fun n : Fin (winCard i w Symbol State) => win ((Fintype.equivFin _).symm n)

/-- `chk` computes local consistency of a window: its specification, the hypothesis of the
correctness of the tableau (`Correct.lean`); `S3` supplies the circuit. -/
def IsCheckCircuit (M : MultiInputTM i w Symbol State) (acc : Symbol) (chk : Circuit) : Prop :=
  ∀ win : WinVar i w Symbol State → Bool, chk.evalBits (winBits win) = true ↔ checkPred M acc win

/-- The input variables of the check circuit at a window: the `n`-th window variable. -/
noncomputable def inpOf (t : Fin S) (js : Tape i w → Center S) (n : ℕ) : TabVar i w Symbol State S G :=
  if h : n < winCard i w Symbol State then winVarOf t js ((Fintype.equivFin _).symm ⟨n, h⟩)
  else .emitted 0

/-- The gate variables of the check circuit at a window. -/
def auxOf (t : Fin S) (js : Tape i w → Center S) (g : ℕ) : TabVar i w Symbol State S G :=
  if h : g < G then .aux t js ⟨g, h⟩ else .emitted 0

/-- A unit clause. -/
def unit (v : TabVar i w Symbol State S G) (b : Bool) : Clause3 (TabVar i w Symbol State S G) :=
  cl ⟨v, b⟩ ⟨v, b⟩ ⟨v, b⟩

/-- The clause `¬a ∨ b`. -/
def imp2 (a b : TabVar i w Symbol State S G) : Clause3 (TabVar i w Symbol State S G) :=
  cl ⟨a, false⟩ ⟨b, true⟩ ⟨b, true⟩

/-- The clause `¬a ∨ ¬b`. -/
def nand2 (a b : TabVar i w Symbol State S G) : Clause3 (TabVar i w Symbol State S G) :=
  cl ⟨a, false⟩ ⟨b, false⟩ ⟨b, false⟩

variable (M : MultiInputTM i w Symbol State) (acc s₀ s₁ : Symbol) (S) (G)
  (fixed : Fin i → Option (List Symbol))

/-- The start rows: heads on their first cells, the start state, the fixed input tapes
holding their strings, the work tapes blank. -/
def startClauses : Cnf3 (TabVar i w Symbol State S G) :=
  {c | ∃ d p, c = unit (.head 0 d p) (decide (p = startCell S d))} ∪
  {c | ∃ q, c = unit (.state 0 q) (decide (q = some M.q₀))} ∪
  {c | ∃ j x p v, fixed j = some x ∧ c = unit (.cell 0 (.inl j) p v) (decide (v = inputCellVal x p))} ∪
  {c | ∃ j p v, c = unit (.cell 0 (.inr j) p v) (decide (v = workCellVal₀ p))}

/-- The free input tapes at time `0`: boundary cells, the cell before the input blank, the
other cells one of `s₀`, `s₁`, blank, exactly one of them, with blanks trailing. -/
def freeClauses : Cnf3 (TabVar i w Symbol State S G) :=
  {c | ∃ j p v, fixed j = none ∧ p.IsBdry ∧ c = unit (.cell 0 (.inl j) p v) (decide (v = .bdry))} ∪
  {c | ∃ j p v, fixed j = none ∧ ¬ p.IsBdry ∧ v ≠ .sym s₀ ∧ v ≠ .sym s₁ ∧ v ≠ .blank ∧
    c = unit (.cell 0 (.inl j) p v) false} ∪
  {c | ∃ j v, fixed j = none ∧
    c = unit (.cell 0 (.inl j) ⟨2, by unfold numCells; omega⟩ v) (decide (v = .blank))} ∪
  {c | ∃ j p, fixed j = none ∧ ¬ p.IsBdry ∧
    c = cl ⟨.cell 0 (.inl j) p (.sym s₀), true⟩ ⟨.cell 0 (.inl j) p (.sym s₁), true⟩
      ⟨.cell 0 (.inl j) p .blank, true⟩} ∪
  {c | ∃ j p v v', fixed j = none ∧ ¬ p.IsBdry ∧ v ≠ v' ∧
    c = nand2 (.cell 0 (.inl j) p v) (.cell 0 (.inl j) p v')} ∪
  {c | ∃ (j : Fin i) (p p' : Pos S), fixed j = none ∧ 2 < (p : ℕ) ∧ ¬ p'.IsBdry ∧ p < p' ∧
    c = imp2 (.cell 0 (.inl j) p .blank) (.cell 0 (.inl j) p' .blank)}

/-- The boundary rows: boundary cells hold the marker and carry no head, at every time. -/
def bdryClauses : Cnf3 (TabVar i w Symbol State S G) :=
  {c | ∃ t d p v, p.IsBdry ∧ c = unit (.cell t d p v) (decide (v = .bdry))} ∪
  {c | ∃ t d p, p.IsBdry ∧ c = unit (.head t d p) false}

/-- The emission bookkeeping: nothing emitted before time `0`, `emitted (t + 1) ↔ emitted t
∨ emitOne t`, no emission after an emission, nothing but `acc` ever emitted. -/
def emitClauses : Cnf3 (TabVar i w Symbol State S G) :=
  {unit (.emitted 0) false} ∪
  {c | ∃ t : Fin S, c = cl ⟨.emitted t.succ, false⟩ ⟨.emitted t.castSucc, true⟩ ⟨.emitOne t, true⟩} ∪
  {c | ∃ t : Fin S, c = imp2 (.emitted t.castSucc) (.emitted t.succ)} ∪
  {c | ∃ t : Fin S, c = imp2 (.emitOne t) (.emitted t.succ)} ∪
  {c | ∃ t : Fin S, c = nand2 (.emitOne t) (.emitted t.castSucc)} ∪
  {c | ∃ t : Fin S, c = unit (.emitBad t) false}

/-- The acceptance row: halted at time `S`, and `acc` emitted. -/
def finalClauses : Cnf3 (TabVar i w Symbol State S G) :=
  {unit (.state (Fin.last S) none) true, unit (.emitted (Fin.last S)) true}

/-- The window clauses: the circuit-to-3SAT formula of the check circuit at every step and
window. -/
noncomputable def windowClauses (chk : Circuit) : Cnf3 (TabVar i w Symbol State S chk.gates.length) :=
  {c | ∃ (t : Fin S) (js : Tape i w → Center S), c ∈ chk.tseitin (inpOf t js) (auxOf t js)}

/-- **The tableau formula.** -/
noncomputable def tableau (M : MultiInputTM i w Symbol State) (s₀ s₁ : Symbol) (S : ℕ)
    (fixed : Fin i → Option (List Symbol)) (chk : Circuit) :
    Cnf3 (TabVar i w Symbol State S chk.gates.length) :=
  startClauses (S := S) (G := chk.gates.length) M fixed ∪
    freeClauses (S := S) (G := chk.gates.length) s₀ s₁ fixed ∪
    bdryClauses (S := S) (G := chk.gates.length) ∪ emitClauses (S := S) (G := chk.gates.length) ∪
    finalClauses (S := S) (G := chk.gates.length) ∪ windowClauses (S := S) chk

end Formula

/-! ## The assignment of a run -/

section Run

variable {i w : ℕ} {Symbol State : Type*} [Fintype Symbol] [DecidableEq Symbol] [Fintype State]
  [DecidableEq State] {S : ℕ}
  (M : MultiInputTM i w Symbol State) (acc : Symbol) {input : Fin i → List Symbol}

open MultiInputTM

/-- The value of cell `p` of tape `d` in a configuration. -/
def cellValAt (c : Cfg i w Symbol State input) (d : Tape i w) (p : Pos S) : CellVal Symbol :=
  match d with
  | .inl j => inputCellVal (input j) p
  | .inr j => if p.IsBdry then .bdry else .ofOpt (c.workTapes j ((p : ℤ) - (S + 3)))

/-- The cell of the head of tape `d`, as an integer. -/
def headCell (c : Cfg i w Symbol State input) : Tape i w → ℤ
  | .inl j => (c.inputPos j : ℤ) + 2
  | .inr j => c.workTapePos j + (S + 3)

/-- The configuration at time `t` of the run on `input`. -/
def cfgAt (t : ℕ) : Cfg i w Symbol State input := M.configs (M.initCfg input) t

/-- The assignment of the run on the non-auxiliary variables. -/
def baseAssign (G : ℕ) : TabVar i w Symbol State S G → Bool
  | .cell t d p v => decide (cellValAt (S := S) (cfgAt M (input := input) t) d p = v)
  | .head t d p => decide (headCell (S := S) (cfgAt M (input := input) t) d = p)
  | .state t q => decide ((cfgAt M (input := input) t).state = q)
  | .emitOne t => decide (M.outputSymbol (cfgAt M (input := input) t) = some acc)
  | .emitBad t => decide (M.outputSymbol (cfgAt M (input := input) t) ≠ none ∧
      M.outputSymbol (cfgAt M (input := input) t) ≠ some acc)
  | .emitted t => decide (M.outputString (M.initCfg input) t ≠ [])
  | .aux _ _ _ => false

/-- The assignment of the run: the encodings of its configurations, and on the auxiliary
variables the gate values of the check circuit at every window. -/
noncomputable def runAssign (chk : Circuit) : TabVar i w Symbol State S chk.gates.length → Bool
  | .aux t js g => chk.valueAt (fun n => baseAssign M acc (input := input) chk.gates.length
      (inpOf (G := chk.gates.length) t js n)) g
  | v => baseAssign M acc (input := input) chk.gates.length v

end Run

end MIPRE.TM.CookLevin

end

/- MIPRE.TM.CookLevin.Semantics -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The windows of a run are locally consistent

`localCfgOf M acc c js` is the local configuration read off a configuration `c` and its
successor at the window `js`; its encoding is the assignment of the run on the window's
variables (`encode_localCfgOf`), and it is locally consistent
(`locallyConsistent_localCfgOf`): the completeness half of the tableau's correctness
(`planning/succinct-cook-levin.md`, S1). The proof is the case analysis of the paper's
`lem:correct-tableau` on where the heads are, with the clamping of the input heads
(`Turing.moveInputPos`) matched against the tableau's rule (`newOffset`).
-/

namespace MIPRE.TM.CookLevin

open Turing SAT MultiInputTM
open MultiTapeTM (moveInputPos moveInputPos_zero moveInputPos_neg_of_ne_left
  moveInputPos_pos_of_ne_right)

section

variable {i w : ℕ} {Symbol State : Type*} [Fintype Symbol] [DecidableEq Symbol] [Fintype State]
  [DecidableEq State] {S : ℕ}

/-! ## Positions -/

@[simp] theorem cellIdx_val (c : Center S) (δ : Fin 5) : ((cellIdx c δ : Pos S) : ℕ) = c + δ := rfl

@[simp] theorem center_val (c : Center S) : ((center c : Pos S) : ℕ) = c + 2 := rfl

theorem cellIdx_injective (c : Center S) : Function.Injective (cellIdx c) := by
  intro δ δ' h
  have := congrArg (fun p : Pos S => (p : ℕ)) h
  simp only [cellIdx_val] at this
  exact Fin.ext (by omega)

theorem not_isBdry_iff (p : Pos S) : ¬ p.IsBdry ↔ 2 ≤ (p : ℕ) ∧ (p : ℕ) + 2 < numCells S := by
  unfold Pos.IsBdry; omega

/-! ## The local configuration of a run -/

variable (M : MultiInputTM i w Symbol State) (acc : Symbol) {input : Fin i → List Symbol}

/-- The local configuration of a configuration and its successor at the window `js`. -/
def localCfgOf (c : Cfg i w Symbol State input) (js : Tape i w → Center S) :
    LocalCfg i w Symbol State where
  cellPre d δ := cellValAt (S := S) c d (cellIdx (js d) δ)
  headPre d δ := decide (headCell (S := S) c d = cellIdx (js d) δ)
  cellPost d := cellValAt (S := S) (M.step c) d (center (js d))
  headPost d := decide (headCell (S := S) (M.step c) d = center (js d))
  statePre := c.state
  statePost := (M.step c).state
  emitOne := decide (M.outputSymbol c = some acc)
  emitBad := decide (M.outputSymbol c ≠ none ∧ M.outputSymbol c ≠ some acc)

omit [Fintype Symbol] [DecidableEq Symbol] [Fintype State] [DecidableEq State] in
theorem cfgAt_succ (t : ℕ) : cfgAt M (input := input) (t + 1) = M.step (cfgAt M t) :=
  configs_succ_eq_step'

omit [Fintype Symbol] [Fintype State] in
/-- The encoding of the local configuration of the run at `(t, js)` is the run's assignment
on the window's variables. -/
theorem encode_localCfgOf (G : ℕ) (t : Fin S) (js : Tape i w → Center S)
    (v : WinVar i w Symbol State) :
    (localCfgOf M acc (cfgAt M (input := input) t) js).encode v =
      baseAssign M acc (input := input) G (winVarOf (G := G) t js v) := by
  have hs : cfgAt M (input := input) ((t : ℕ) + 1) = M.step (cfgAt M t) := cfgAt_succ M t
  cases v <;> simp [LocalCfg.encode, localCfgOf, winVarOf, baseAssign, hs, Fin.val_castSucc,
    Fin.val_succ]

/-! ## Heads -/

omit [Fintype Symbol] [Fintype State] [DecidableEq State] in
/-- The head of tape `d` is in the window at offset `δ` iff its cell is that cell. -/
theorem headPre_localCfgOf (c : Cfg i w Symbol State input) (js : Tape i w → Center S)
    (d : Tape i w) (δ : Fin 5) :
    (localCfgOf M acc c js).headPre d δ = true ↔
      headCell (S := S) c d = ((cellIdx (js d) δ : Pos S) : ℕ) := by
  simp [localCfgOf]

omit [Fintype Symbol] [Fintype State] [DecidableEq State] in
theorem headAt_localCfgOf (c : Cfg i w Symbol State input) (js : Tape i w → Center S)
    (d : Tape i w) (δ : Fin 5) (h : headCell (S := S) c d = ((cellIdx (js d) δ : Pos S) : ℕ)) :
    (localCfgOf M acc c js).HeadAt d δ := by
  intro δ'
  simp only [localCfgOf, cellIdx_val, h]
  by_cases hδ : δ' = δ
  · subst hδ; simp
  · have : (js d : ℕ) + (δ : ℕ) ≠ (js d : ℕ) + (δ' : ℕ) := by
      intro e; exact hδ (Fin.ext (by omega)).symm
    simp [hδ]
    omega

omit [Fintype Symbol] [Fintype State] [DecidableEq State] in
/-- No two heads of a tape in a window of a run. -/
theorem not_twoHeads_localCfgOf (c : Cfg i w Symbol State input) (js : Tape i w → Center S)
    (d : Tape i w) : ¬ (localCfgOf M acc c js).TwoHeads d := by
  rintro ⟨δ, δ', hne, h, h'⟩
  rw [headPre_localCfgOf] at h h'
  exact hne (cellIdx_injective (js d) (Fin.ext (by simp only [cellIdx_val] at h h' ⊢; omega)))

/-! ## The step, componentwise -/

omit [Fintype Symbol] [Fintype State] [DecidableEq State] [DecidableEq Symbol] in
theorem step_state (c : Cfg i w Symbol State input) {q : State} (hst : c.state = some q) :
    (M.step c).state = (M.tr q c.inputSymbols c.workTapeSymbols).q' := by
  unfold step; rw [hst]

omit [Fintype Symbol] [Fintype State] [DecidableEq State] [DecidableEq Symbol] in
theorem step_inputPos (c : Cfg i w Symbol State input) {q : State} (hst : c.state = some q)
    (j : Fin i) : (M.step c).inputPos j =
      moveInputPos (c.inputPos j) ((M.tr q c.inputSymbols c.workTapeSymbols).inputMoves j) := by
  unfold step; rw [hst]

omit [Fintype Symbol] [Fintype State] [DecidableEq State] [DecidableEq Symbol] in
theorem step_workTapePos (c : Cfg i w Symbol State input) {q : State} (hst : c.state = some q)
    (j : Fin w) : (M.step c).workTapePos j =
      c.workTapePos j + ((M.tr q c.inputSymbols c.workTapeSymbols).workActions j).2 := by
  unfold step; rw [hst]

omit [Fintype Symbol] [Fintype State] [DecidableEq State] [DecidableEq Symbol] in
theorem step_workTapes (c : Cfg i w Symbol State input) {q : State} (hst : c.state = some q)
    (j : Fin w) : (M.step c).workTapes j =
      match ((M.tr q c.inputSymbols c.workTapeSymbols).workActions j).1 with
      | none => c.workTapes j
      | some s => Function.update (c.workTapes j) (c.workTapePos j) s := by
  unfold step; rw [hst]; rfl

omit [Fintype Symbol] [DecidableEq Symbol] [Fintype State] [DecidableEq State] in
theorem moveInputPos_sub_le {n : ℕ} (p : Fin (n + 2)) (m : SignType) :
    -1 ≤ ((moveInputPos p m : ℕ) : ℤ) - (p : ℤ) ∧ ((moveInputPos p m : ℕ) : ℤ) - (p : ℤ) ≤ 1 := by
  have hp := p.isLt
  unfold moveInputPos
  dsimp only
  split_ifs with h <;> cases m <;> simp only [SignType.cast] at h ⊢ <;> omega

omit [Fintype Symbol] [DecidableEq Symbol] [Fintype State] [DecidableEq State] in
/-- A head moves by at most one cell in a step. -/
theorem headCell_step_le (c : Cfg i w Symbol State input) (d : Tape i w) :
    -1 ≤ headCell (S := S) (M.step c) d - headCell (S := S) c d ∧
      headCell (S := S) (M.step c) d - headCell (S := S) c d ≤ 1 := by
  cases hst : c.state with
  | none => rw [step_of_halt hst]; omega
  | some q =>
    cases d with
    | inl j =>
      simp only [headCell, step_inputPos M c hst]
      have := moveInputPos_sub_le (c.inputPos j)
        ((M.tr q c.inputSymbols c.workTapeSymbols).inputMoves j)
      omega
    | inr j =>
      simp only [headCell, step_workTapePos M c hst]
      cases ((M.tr q c.inputSymbols c.workTapeSymbols).workActions j).2 <;>
        simp [SignType.cast]

omit [Fintype Symbol] [Fintype State] [DecidableEq State] in
/-- A tape whose head is not near the center keeps its center cell and has no head there
after the step. -/
theorem far_localCfgOf (c : Cfg i w Symbol State input) (js : Tape i w → Center S) (d : Tape i w)
    (hfar : (localCfgOf M acc c js).HeadFar d) :
    (localCfgOf M acc c js).cellPost d = (localCfgOf M acc c js).cellPre d 2 ∧
      (localCfgOf M acc c js).headPost d = false := by
  obtain ⟨h1, h2, h3⟩ := hfar
  simp only [localCfgOf, decide_eq_false_iff_not, cellIdx_val, Fin.val_one, Fin.val_two,
    show ((3 : Fin 5) : ℕ) = 3 from rfl, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h1 h2 h3
  have hstep := headCell_step_le (S := S) M c d
  have hne : headCell (S := S) (M.step c) d ≠ ((center (js d) : Pos S) : ℕ) := by
    simp only [center_val, Nat.cast_add, Nat.cast_ofNat]; omega
  refine ⟨?_, by simpa [localCfgOf] using hne⟩
  simp only [localCfgOf, center]
  cases d with
  | inl j => rfl
  | inr j =>
    simp only [cellValAt]
    split_ifs with hb
    · rfl
    · congr 1
      cases hst : c.state with
      | none => rw [step_of_halt hst]
      | some q =>
        rw [step_workTapes M c hst]
        cases ((M.tr q c.inputSymbols c.workTapeSymbols).workActions j).1 with
        | none => rfl
        | some s =>
          simp only
          rw [Function.update_of_ne]
          simp only [headCell] at h2
          simp only [cellIdx_val, Fin.val_two, Nat.cast_add, Nat.cast_ofNat]
          omega

/-! ## The cells under the heads -/

omit [Fintype Symbol] [Fintype State] [DecidableEq State] [DecidableEq Symbol] in
/-- An interior input cell: the symbol of the input at index `p - 3`, if any, else a blank. -/
theorem inputCellVal_eq (x : List Symbol) (p : Pos S) (hnb : ¬ p.IsBdry) :
    inputCellVal x p =
      if 3 ≤ (p : ℕ) then
        (match x[(p : ℕ) - 3]? with
          | some s => CellVal.sym s
          | none => CellVal.blank)
      else .blank := by
  unfold inputCellVal
  rw [if_neg hnb]
  by_cases h3 : 3 ≤ (p : ℕ)
  · rw [if_pos h3]
    by_cases hl : (p : ℕ) - 3 < x.length
    · rw [dif_pos ⟨h3, hl⟩, List.getElem?_eq_getElem hl]
    · rw [dif_neg (fun h => hl h.2), List.getElem?_eq_none (by omega)]
  · rw [if_neg h3, dif_neg (fun h => h3 h.1)]

omit [Fintype Symbol] [Fintype State] [DecidableEq State] [DecidableEq Symbol] in
theorem inputCellVal_ne_bdry (x : List Symbol) (p : Pos S) (hnb : ¬ p.IsBdry) :
    inputCellVal x p ≠ .bdry := by
  unfold inputCellVal
  rw [if_neg hnb]
  split_ifs <;> simp

omit [Fintype Symbol] [Fintype State] [DecidableEq State] [DecidableEq Symbol] in
theorem inputCellVal_bdry_iff (x : List Symbol) (p : Pos S) :
    inputCellVal x p = .bdry ↔ p.IsBdry := by
  unfold inputCellVal
  split_ifs <;> simp_all

omit [Fintype Symbol] [Fintype State] [DecidableEq State] [DecidableEq Symbol] in
/-- The symbol under an input head is the cell of the tableau at the head's cell. -/
theorem toOpt_inputCellVal_headCell (c : Cfg i w Symbol State input) (j : Fin i) (p : Pos S)
    (hp : (p : ℕ) = (c.inputPos j : ℕ) + 2) (hnb : ¬ p.IsBdry) :
    (inputCellVal (input j) p).toOpt = c.inputSymbol j := by
  have hlt := (c.inputPos j).isLt
  rw [inputCellVal_eq (input j) p hnb]
  unfold Cfg.inputSymbol
  by_cases h0 : c.inputPos j = 0
  · have h0' : (c.inputPos j : ℕ) = 0 := by rw [h0]; rfl
    rw [dif_pos h0, if_neg (by omega)]
    rfl
  · have h0' : (c.inputPos j : ℕ) ≠ 0 := fun h => h0 (Fin.ext h)
    rw [dif_neg h0, if_pos (by omega)]
    have hidx : (p : ℕ) - 3 = (c.inputPos j : ℕ) - 1 := by omega
    rw [hidx]
    -- `c.inputPos j = (input j).length + 1` is an equality in `ℕ`, the coercion going left
    by_cases h1 : c.inputPos j = (input j).length + 1
    · rw [dif_pos h1, List.getElem?_eq_none (by omega)]
      rfl
    · rw [dif_neg h1, List.getElem?_eq_getElem (by omega)]
      rfl

omit [Fintype Symbol] [Fintype State] [DecidableEq State] [DecidableEq Symbol] in
theorem cellValAt_inr (c : Cfg i w Symbol State input) (j : Fin w) (p : Pos S) (hnb : ¬ p.IsBdry) :
    cellValAt (S := S) c (.inr j) p = .ofOpt (c.workTapes j ((p : ℤ) - (S + 3))) := by
  simp [cellValAt, hnb]

/-! ## Head positions -/

/-- The bounds under which every head is on an interior cell; they hold at every time
`t ≤ S` of a run (`headsIn_cfgAt`), since a head moves at most one position per step. -/
structure HeadsIn (c : Cfg i w Symbol State input) (S : ℕ) : Prop where
  input_pos : ∀ j, (c.inputPos j : ℕ) ≤ 2 * S + 2
  work_pos : ∀ j, -(S : ℤ) ≤ c.workTapePos j ∧ c.workTapePos j ≤ S

omit [Fintype Symbol] [Fintype State] [DecidableEq State] [DecidableEq Symbol] in
theorem HeadsIn.headCell_bounds {c : Cfg i w Symbol State input} (h : HeadsIn c S) (d : Tape i w) :
    2 ≤ headCell (S := S) c d ∧ headCell (S := S) c d + 2 < numCells S := by
  have hnc : numCells S = 2 * S + 7 := rfl
  cases d with
  | inl j =>
    have := h.input_pos j
    simp only [headCell]; omega
  | inr j =>
    have := h.work_pos j
    simp only [headCell]; omega

/-! ## The full step -/

omit [Fintype Symbol] [DecidableEq Symbol] [Fintype State] [DecidableEq State] in
theorem moveInputPos_neg_zero {n : ℕ} : moveInputPos (0 : Fin (n + 2)) .neg = 0 := by
  apply Fin.ext
  simp [moveInputPos, SignType.cast]

omit [Fintype Symbol] [DecidableEq Symbol] [Fintype State] [DecidableEq State] in
theorem moveInputPos_pos_right {n : ℕ} (p : Fin (n + 2)) (h : (p : ℕ) = n + 1) :
    moveInputPos p .pos = p := by
  apply Fin.ext
  unfold moveInputPos
  rw [dif_neg (by simp [SignType.cast]; omega)]
  simp [h]

omit [Fintype Symbol] [Fintype State] [DecidableEq State] in
/-- When every head is at an offset `1..3`, the local configuration of the run satisfies the
full transition check. -/
theorem fullStep_localCfgOf (c : Cfg i w Symbol State input) (js : Tape i w → Center S)
    (hin : HeadsIn c S) (δ : Tape i w → Fin 5)
    (hδ : ∀ d, 1 ≤ (δ d : ℕ) ∧ (δ d : ℕ) ≤ 3 ∧ (localCfgOf M acc c js).HeadAt d (δ d)) :
    FullStep M acc (localCfgOf M acc c js) δ := by
  -- the head of every tape is at the cell `js d + δ d`
  have hhead : ∀ d, headCell (S := S) c d = (js d : ℤ) + (δ d : ℕ) := by
    intro d
    have h := (hδ d).2.2 (δ d)
    simp only [localCfgOf, cellIdx_val, decide_true] at h
    have h' := of_decide_eq_true h
    push_cast at h'
    exact h'
  have hbd := fun d => hin.headCell_bounds (S := S) d
  cases hst : c.state with
  | none =>
    simp only [FullStep, localCfgOf, hst]
    refine ⟨fun d => ?_, fun d => ?_, ?_, ?_, ?_⟩
    · rw [step_of_halt hst]; rfl
    · rw [step_of_halt hst]; rfl
    · rw [step_of_halt hst, hst]
    · simp [outputSymbol, hst]
    · simp [outputSymbol, hst]
  | some q =>
    simp only [FullStep, localCfgOf, hst]
    have hnb : ∀ d, ¬ (cellIdx (js d) (δ d) : Pos S).IsBdry := by
      intro d
      rw [not_isBdry_iff]
      have := hbd d
      have := hhead d
      simp only [cellIdx_val]; omega
    -- the cells under the heads carry the symbols the machine reads
    have hcell_in : ∀ j, (cellValAt (S := S) c (.inl j) (cellIdx (js (.inl j)) (δ (.inl j)))).toOpt =
        c.inputSymbol j := by
      intro j
      have := hhead (.inl j)
      simp only [headCell] at this
      exact toOpt_inputCellVal_headCell c j _ (by simp only [cellIdx_val]; omega)
        (hnb (.inl j))
    have hcell_wk : ∀ j, (cellValAt (S := S) c (.inr j) (cellIdx (js (.inr j)) (δ (.inr j)))).toOpt =
        c.workTapeSymbols j := by
      intro j
      rw [cellValAt_inr c j _ (hnb _), CellVal.toOpt_ofOpt]
      have := hhead (.inr j)
      simp only [headCell] at this
      simp only [Cfg.workTapeSymbols]
      congr 1
      simp only [cellIdx_val]
      push_cast at this ⊢; omega
    have hin' : (fun j => (cellValAt (S := S) c (.inl j) (cellIdx (js (.inl j)) (δ (.inl j)))).toOpt) =
        c.inputSymbols := funext hcell_in
    have hwk' : (fun j => (cellValAt (S := S) c (.inr j) (cellIdx (js (.inr j)) (δ (.inr j)))).toOpt) =
        c.workTapeSymbols := funext hcell_wk
    refine ⟨fun d => ?_, ?_⟩
    · -- no head on a boundary cell
      cases d with
      | inl j => exact inputCellVal_ne_bdry _ _ (hnb _)
      | inr j => rw [cellValAt_inr c j _ (hnb _)]; cases c.workTapes j _ <;> simp [CellVal.ofOpt]
    simp only [hin', hwk']
    have hcnb : ∀ d, ¬ (center (js d) : Pos S).IsBdry := by
      intro d; rw [not_isBdry_iff]; have := (js d).isLt; have hnc : numCells S = 2 * S + 7 := rfl
      simp only [center_val]; omega
    refine ⟨fun j => rfl, fun j => ?_, fun j => ?_, fun j => ?_, step_state M c hst, ?_, ?_⟩
    · -- work cells
      rw [cellValAt_inr _ j _ (hcnb _), step_workTapes M c hst,
        cellValAt_inr c j (cellIdx (js (.inr j)) 2) (hcnb (.inr j))]
      have hh := hhead (.inr j)
      simp only [headCell] at hh
      by_cases h2 : δ (.inr j) = 2
      · rw [if_pos h2]
        have hpos : ((center (js (.inr j)) : Pos S) : ℤ) - (S + 3) = c.workTapePos j := by
          simp only [center_val]; rw [h2] at hh; simp only [Fin.val_two] at hh; push_cast at hh ⊢; omega
        cases ((M.tr q c.inputSymbols c.workTapeSymbols).workActions j).1 with
        | none => rfl
        | some s =>
          simp only
          rw [hpos, Function.update_self]
      · rw [if_neg h2]
        cases ((M.tr q c.inputSymbols c.workTapeSymbols).workActions j).1 with
        | none => rfl
        | some s =>
          simp only
          have hne : ((center (js (.inr j)) : Pos S) : ℤ) - (S + 3) ≠ c.workTapePos j := by
            simp only [center_val]
            push_cast at hh ⊢
            intro he
            apply h2
            apply Fin.ext
            simp only [Fin.val_two]
            omega
          rw [Function.update_of_ne hne]
          rfl
    · -- input heads
      have hh := hhead (.inl j)
      simp only [headCell] at hh
      have hlt := (c.inputPos j).isLt
      have hlen := hin.input_pos j
      have h1 := (hδ (.inl j)).1
      have h3 := (hδ (.inl j)).2.1
      simp only [headCell, step_inputPos M c hst, center_val, newOffset, true_and]
      -- the neighbor cell and the head cell
      have hnbr : cellValAt (S := S) c (.inl j) (cellIdx (js (.inl j)) ⟨(δ (.inl j) : ℕ) - 1, by omega⟩) = .bdry ↔
          (c.inputPos j : ℕ) = 0 := by
        show inputCellVal (S := S) (input j) _ = .bdry ↔ _
        rw [inputCellVal_bdry_iff, Pos.IsBdry]
        have hnc : numCells S = 2 * S + 7 := rfl
        simp only [cellIdx_val]
        omega
      have hself : cellValAt (S := S) c (.inl j) (cellIdx (js (.inl j)) (δ (.inl j))) = .blank ↔
          ((c.inputPos j : ℕ) = 0 ∨ (c.inputPos j : ℕ) = (input j).length + 1) := by
        show inputCellVal (S := S) (input j) _ = .blank ↔ _
        rw [inputCellVal_eq _ _ (hnb (.inl j))]
        have hp : ((cellIdx (js (.inl j)) (δ (.inl j)) : Pos S) : ℕ) = (c.inputPos j : ℕ) + 2 := by
          simp only [cellIdx_val]; omega
        rw [hp]
        by_cases h0 : (c.inputPos j : ℕ) = 0
        · rw [if_neg (by omega)]; simp [h0]
        · rw [if_pos (by omega)]
          have hidx : (c.inputPos j : ℕ) + 2 - 3 = (c.inputPos j : ℕ) - 1 := by omega
          rw [hidx]
          by_cases h1 : (c.inputPos j : ℕ) = (input j).length + 1
          · rw [List.getElem?_eq_none (by omega)]; simp [h1]
          · rw [List.getElem?_eq_getElem (by omega)]; simp [h0, h1]
      cases hm : (M.tr q c.inputSymbols c.workTapeSymbols).inputMoves j with
      | zero =>
        have hz : moveInputPos (c.inputPos j) SignType.zero = c.inputPos j := moveInputPos_zero _
        rw [hz]
        apply decide_eq_decide.mpr
        push_cast at hh ⊢; omega
      | neg =>
        dsimp only
        by_cases h0 : c.inputPos j = 0
        · have h0' : (c.inputPos j : ℕ) = 0 := by rw [h0]; rfl
          rw [h0, moveInputPos_neg_zero, if_pos (hnbr.mpr h0')]
          apply decide_eq_decide.mpr
          simp only [Fin.val_zero]
          rw [h0'] at hh
          push_cast at hh ⊢; omega
        · have h0' : (c.inputPos j : ℕ) ≠ 0 := fun h => h0 (Fin.ext h)
          rw [moveInputPos_neg_of_ne_left _ h0, if_neg (fun h => h0' (hnbr.mp h))]
          apply decide_eq_decide.mpr
          push_cast at hh ⊢; omega
      | pos =>
        dsimp only
        by_cases hr : (c.inputPos j : ℕ) = (input j).length + 1
        · rw [moveInputPos_pos_right _ hr, if_pos ⟨hself.mpr (Or.inr hr), fun h => by
            have := hnbr.mp h; omega⟩]
          apply decide_eq_decide.mpr
          push_cast at hh ⊢; omega
        · rw [moveInputPos_pos_of_ne_right _ hr]
          rw [if_neg]
          · apply decide_eq_decide.mpr
            push_cast at hh ⊢; omega
          · rintro ⟨hb, hnb'⟩
            rcases hself.mp hb with h0 | h0
            · exact hnb' (hnbr.mpr h0)
            · exact hr h0
    · -- work heads
      have hh := hhead (.inr j)
      simp only [headCell] at hh
      simp only [headCell, step_workTapePos M c hst, center_val, newOffset]
      cases ((M.tr q c.inputSymbols c.workTapeSymbols).workActions j).2 <;>
        simp only [SignType.cast, Bool.false_eq_true, false_and, if_false] <;>
        apply decide_eq_decide.mpr <;> push_cast at hh ⊢ <;> omega
    · simp [outputSymbol, hst]
    · simp [outputSymbol, hst]

omit [Fintype Symbol] [Fintype State] [DecidableEq State] in
/-- **The windows of a run are locally consistent.** -/
theorem locallyConsistent_localCfgOf (c : Cfg i w Symbol State input) (js : Tape i w → Center S)
    (hin : HeadsIn c S) : LocallyConsistent M acc (localCfgOf M acc c js) := by
  classical
  refine Or.inr ⟨fun d hfar => far_localCfgOf M acc c js d hfar, ?_⟩
  by_cases hall : ∀ d, ∃ δ : Fin 5, 1 ≤ (δ : ℕ) ∧ (δ : ℕ) ≤ 3 ∧ (localCfgOf M acc c js).HeadAt d δ
  · choose δ hδ using hall
    exact Or.inl ⟨δ, hδ, fullStep_localCfgOf M acc c js hin δ hδ⟩
  · exact Or.inr hall

end

end MIPRE.TM.CookLevin

end

/- MIPRE.TM.CookLevin.Correct -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# Correctness of the Cook–Levin tableau

The tableau formula of `S` steps of a machine `M` (`tableau`) is satisfiable, with the fixed
input tapes holding their strings, iff `M` accepts some completion of the free input tapes
within `S` steps (`planning/succinct-cook-levin.md`, S1; `answer_reduction.tex`
`lem:correct-tableau`). Acceptance is `AcceptsIn`: halted at time `S` with output string
exactly `[acc]`.

* **Completeness** (`tableau_sat_of_acceptsIn`): the assignment of an accepting run
  (`runAssign`) satisfies every clause; the window clauses because the windows of a run are
  locally consistent (`locallyConsistent_localCfgOf`) and the check circuit computes local
  consistency, its specification being the hypothesis `hchk`.
* **Soundness** (`acceptsIn_of_tableau_sat`): a satisfying assignment determines the free
  input strings from its time-`0` rows, and its rows encode the configurations of the run on
  those inputs, by induction on time: at each step the window clauses force, through the
  check circuit, local consistency of every window, and a locally consistent window whose
  time-`t` part is that of a configuration has the time-`t + 1` part of its successor
  (`post_of_pre`). The acceptance row and the emission bookkeeping then give acceptance.

Both directions use the head bounds `headsIn_cfgAt`: along a run, a head moves at most one
cell per step, so at every time `t ≤ S` every head is on an interior cell of the tableau.
-/

namespace MIPRE.TM.CookLevin

open Turing SAT MultiInputTM
open MultiTapeTM (moveInputPos)

section

variable {i w : ℕ} {Symbol State : Type*} [Fintype Symbol] [DecidableEq Symbol] [Fintype State]
  [DecidableEq State] {S : ℕ}
  (M : MultiInputTM i w Symbol State) (acc : Symbol) {input : Fin i → List Symbol}

/-- Acceptance within `S` steps: halted at time `S`, having output exactly `[acc]`. -/
def AcceptsIn (input : Fin i → List Symbol) (S : ℕ) : Prop :=
  (M.configs (M.initCfg input) S).state = none ∧ M.outputString (M.initCfg input) S = [acc]

/-! ## Head bounds along a run -/

omit [Fintype Symbol] [DecidableEq Symbol] [Fintype State] [DecidableEq State] in
theorem cfgAt_zero : cfgAt M (input := input) 0 = M.initCfg input := configs_zero

omit [Fintype Symbol] [DecidableEq Symbol] [Fintype State] [DecidableEq State] in
theorem cfgAt_zero' : cfgAt M (input := input) ((0 : Fin (S + 1)) : ℕ) = M.initCfg input :=
  configs_zero

omit [Fintype Symbol] [DecidableEq Symbol] [Fintype State] [DecidableEq State] in
theorem SignType.cast_bounds (m : SignType) : -1 ≤ (m : ℤ) ∧ (m : ℤ) ≤ 1 := by
  cases m <;> simp [SignType.cast]

omit [Fintype Symbol] [Fintype State] [DecidableEq State] [DecidableEq Symbol] in
/-- An input head is at position at most `t + 1` at time `t`. -/
theorem inputPos_cfgAt_le (t : ℕ) (j : Fin i) :
    ((cfgAt M (input := input) t).inputPos j : ℕ) ≤ t + 1 := by
  induction t with
  | zero => simp [cfgAt]
  | succ t ih =>
    rw [cfgAt_succ]
    cases hst : (cfgAt M (input := input) t).state with
    | none => rw [step_of_halt hst]; omega
    | some q =>
      rw [step_inputPos M _ hst]
      have := moveInputPos_sub_le ((cfgAt M (input := input) t).inputPos j)
        ((M.tr q (cfgAt M (input := input) t).inputSymbols (cfgAt M (input := input) t).workTapeSymbols).inputMoves j)
      omega

omit [Fintype Symbol] [Fintype State] [DecidableEq State] [DecidableEq Symbol] in
/-- A work head is at a position of absolute value at most `t` at time `t`. -/
theorem workTapePos_cfgAt_bounds (t : ℕ) (j : Fin w) :
    -(t : ℤ) ≤ (cfgAt M (input := input) t).workTapePos j ∧
      (cfgAt M (input := input) t).workTapePos j ≤ t := by
  induction t with
  | zero => simp [cfgAt]
  | succ t ih =>
    rw [cfgAt_succ]
    cases hst : (cfgAt M (input := input) t).state with
    | none => rw [step_of_halt hst]; push_cast; omega
    | some q =>
      rw [step_workTapePos M _ hst]
      have := SignType.cast_bounds
        ((M.tr q (cfgAt M (input := input) t).inputSymbols (cfgAt M (input := input) t).workTapeSymbols).workActions j).2
      push_cast; omega

omit [Fintype Symbol] [Fintype State] [DecidableEq State] [DecidableEq Symbol] in
/-- At every time `t ≤ S`, every head of the run is on an interior cell. -/
theorem headsIn_cfgAt (t : ℕ) (ht : t ≤ S) : HeadsIn (cfgAt M (input := input) t) S where
  input_pos j := by have := inputPos_cfgAt_le M (input := input) t j; omega
  work_pos j := by have := workTapePos_cfgAt_bounds M (input := input) t j; omega

/-! ## The output string of an accepting run -/

omit [Fintype Symbol] [DecidableEq Symbol] [Fintype State] [DecidableEq State] in
theorem outputString_zero (c : Cfg i w Symbol State input) : M.outputString c 0 = [] := by
  simp [outputString]

omit [Fintype Symbol] [DecidableEq Symbol] [Fintype State] [DecidableEq State] in
theorem outputString_succ' (t : ℕ) :
    M.outputString (M.initCfg input) (t + 1) =
      M.outputString (M.initCfg input) t ++ (M.outputSymbol (cfgAt M (input := input) t)).toList :=
  outputString_succ M _ t

omit [Fintype Symbol] [DecidableEq Symbol] [Fintype State] [DecidableEq State] in
/-- The output of `S` steps, split at step `t`. -/
theorem outputString_split (t : ℕ) (ht : t < S) :
    M.outputString (M.initCfg input) S =
      M.outputString (M.initCfg input) t ++ (M.outputSymbol (cfgAt M (input := input) t)).toList ++
        M.outputString (cfgAt M (input := input) (t + 1)) (S - (t + 1)) := by
  have h1 : S = (t + 1) + (S - (t + 1)) := by omega
  conv_lhs => rw [h1]
  rw [outputString_add_eq_append, outputString_succ]
  rfl

theorem singleton_eq_append₃ {α : Type*} {x : α} {A B C : List α} (h : [x] = A ++ B ++ C) :
    (B ≠ [] → A = [] ∧ B = [x] ∧ C = []) ∧ (A ≠ [] → B = []) := by
  have hl := congrArg List.length h
  simp only [List.length_singleton, List.length_append] at hl
  constructor
  · intro hB
    have hB' : 0 < B.length := List.length_pos_iff.mpr hB
    have hA : A = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hC : C = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hA hC
    exact ⟨rfl, by simpa using h.symm, rfl⟩
  · intro hA
    have := List.length_pos_iff.mpr hA
    exact List.eq_nil_of_length_eq_zero (by omega)

omit [Fintype Symbol] [DecidableEq Symbol] [Fintype State] [DecidableEq State] in
/-- In a run whose output over `S` steps is `[acc]`, a step that emits emits `acc`, and
nothing was emitted before it. -/
theorem outputSymbol_of_accepting (hacc : M.outputString (M.initCfg input) S = [acc]) (t : ℕ)
    (ht : t < S) (hne : M.outputSymbol (cfgAt M (input := input) t) ≠ none) :
    M.outputSymbol (cfgAt M (input := input) t) = some acc ∧
      M.outputString (M.initCfg input) t = [] := by
  have h := outputString_split M (input := input) t ht
  rw [hacc] at h
  have hB : (M.outputSymbol (cfgAt M (input := input) t)).toList ≠ [] := by
    cases hm : M.outputSymbol (cfgAt M (input := input) t)
    · exact absurd hm hne
    · simp
  obtain ⟨hA, hB', -⟩ := (singleton_eq_append₃ h).1 hB
  refine ⟨?_, hA⟩
  cases hm : M.outputSymbol (cfgAt M (input := input) t) with
  | none => exact absurd hm hne
  | some s => rw [hm] at hB'; simpa using hB'

/-! ## The assignment of a run, by variable -/

variable (chk : Circuit)

@[simp] theorem runAssign_cell (t : Fin (S + 1)) (d : Tape i w) (p : Pos S) (v : CellVal Symbol) :
    runAssign M acc (input := input) chk (.cell t d p v) =
      baseAssign M acc (input := input) chk.gates.length (.cell t d p v) := rfl

@[simp] theorem runAssign_head (t : Fin (S + 1)) (d : Tape i w) (p : Pos S) :
    runAssign M acc (input := input) chk (.head t d p) =
      baseAssign M acc (input := input) chk.gates.length (.head t d p) := rfl

@[simp] theorem runAssign_state (t : Fin (S + 1)) (q : Option State) :
    runAssign M acc (input := input) chk (.state t q) =
      baseAssign M acc (input := input) chk.gates.length (.state t q) := rfl

@[simp] theorem runAssign_emitOne (t : Fin S) :
    runAssign M acc (input := input) chk (.emitOne t) =
      baseAssign M acc (input := input) chk.gates.length (.emitOne t) := rfl

@[simp] theorem runAssign_emitBad (t : Fin S) :
    runAssign M acc (input := input) chk (.emitBad t) =
      baseAssign M acc (input := input) chk.gates.length (.emitBad t) := rfl

@[simp] theorem runAssign_emitted (t : Fin (S + 1)) :
    runAssign M acc (input := input) chk (.emitted t) =
      baseAssign M acc (input := input) chk.gates.length (.emitted t) := rfl

theorem runAssign_aux (t : Fin S) (js : Tape i w → Center S) (g : Fin chk.gates.length) :
    runAssign M acc (input := input) chk (.aux t js g) =
      chk.valueAt (fun n => baseAssign M acc (input := input) chk.gates.length
        (inpOf (G := chk.gates.length) t js n)) g := rfl

theorem runAssign_winVarOf (t : Fin S) (js : Tape i w → Center S) (v : WinVar i w Symbol State) :
    runAssign M acc (input := input) chk (winVarOf (G := chk.gates.length) t js v) =
      baseAssign M acc (input := input) chk.gates.length (winVarOf (G := chk.gates.length) t js v) := by
  cases v <;> rfl

theorem runAssign_inpOf (t : Fin S) (js : Tape i w → Center S) (n : ℕ) :
    runAssign M acc (input := input) chk (inpOf (G := chk.gates.length) t js n) =
      baseAssign M acc (input := input) chk.gates.length (inpOf (G := chk.gates.length) t js n) := by
  unfold inpOf
  split
  · exact runAssign_winVarOf M acc chk t js _
  · rfl

/-! ## Clause evaluation -/

variable {G : ℕ}

omit [Fintype Symbol] [Fintype State] [DecidableEq Symbol] [DecidableEq State] in
theorem unit_eval (f : TabVar i w Symbol State S G → Bool) (v : TabVar i w Symbol State S G)
    (b : Bool) : (unit v b).eval f = true ↔ f v = b := by
  cases b <;> cases h : f v <;> simp [unit, cl, Clause3.eval, Lit.eval, h]

omit [Fintype Symbol] [Fintype State] [DecidableEq Symbol] [DecidableEq State] in
theorem imp2_eval (f : TabVar i w Symbol State S G → Bool) (a b : TabVar i w Symbol State S G) :
    (imp2 a b).eval f = true ↔ (f a = true → f b = true) := by
  cases ha : f a <;> cases hb : f b <;> simp [imp2, cl, Clause3.eval, Lit.eval, ha, hb]

omit [Fintype Symbol] [Fintype State] [DecidableEq Symbol] [DecidableEq State] in
theorem nand2_eval (f : TabVar i w Symbol State S G → Bool) (a b : TabVar i w Symbol State S G) :
    (nand2 a b).eval f = true ↔ ¬ (f a = true ∧ f b = true) := by
  cases ha : f a <;> cases hb : f b <;> simp [nand2, cl, Clause3.eval, Lit.eval, ha, hb]

omit [Fintype Symbol] [Fintype State] [DecidableEq Symbol] [DecidableEq State] in
theorem cl_eval (f : TabVar i w Symbol State S G → Bool) (l₁ l₂ l₃ : Lit (TabVar i w Symbol State S G)) :
    (cl l₁ l₂ l₃).eval f = true ↔ l₁.eval f = true ∨ l₂.eval f = true ∨ l₃.eval f = true := by
  simp [cl, Clause3.eval, or_assoc]

omit [Fintype Symbol] [Fintype State] [DecidableEq Symbol] [DecidableEq State] in
@[simp] theorem lit_eval_true (f : TabVar i w Symbol State S G → Bool) (v) :
    (Lit.eval f ⟨v, true⟩) = f v := rfl

omit [Fintype Symbol] [Fintype State] [DecidableEq Symbol] [DecidableEq State] in
@[simp] theorem lit_eval_false (f : TabVar i w Symbol State S G → Bool) (v) :
    (Lit.eval f ⟨v, false⟩) = !f v := rfl

/-! ## Cells -/

omit [Fintype Symbol] [Fintype State] [DecidableEq State] [DecidableEq Symbol] in
theorem cellValAt_inl (c : Cfg i w Symbol State input) (j : Fin i) (p : Pos S) :
    cellValAt (S := S) c (.inl j) p = inputCellVal (input j) p := rfl

omit [Fintype Symbol] [Fintype State] [DecidableEq State] [DecidableEq Symbol] in
theorem cellValAt_bdry (c : Cfg i w Symbol State input) (d : Tape i w) (p : Pos S) (hb : p.IsBdry) :
    cellValAt (S := S) c d p = .bdry := by
  cases d with
  | inl j => exact (inputCellVal_bdry_iff _ _).mpr hb
  | inr j => simp [cellValAt, hb]

omit [Fintype Symbol] [Fintype State] [DecidableEq State] [DecidableEq Symbol] in
/-- An interior input cell holds a blank or a symbol of the string. -/
theorem inputCellVal_mem (x : List Symbol) (p : Pos S) (hnb : ¬ p.IsBdry) :
    inputCellVal x p = .blank ∨
      ∃ (k : ℕ) (hk : k < x.length), (p : ℕ) = k + 3 ∧ inputCellVal x p = .sym x[k] := by
  rw [inputCellVal_eq x p hnb]
  by_cases h3 : 3 ≤ (p : ℕ)
  · rw [if_pos h3]
    by_cases hl : (p : ℕ) - 3 < x.length
    · right
      refine ⟨(p : ℕ) - 3, hl, by omega, ?_⟩
      rw [List.getElem?_eq_getElem hl]
    · left
      rw [List.getElem?_eq_none (by omega)]
  · left; rw [if_neg h3]

omit [Fintype Symbol] [Fintype State] [DecidableEq State] [DecidableEq Symbol] in
/-- Cell `2` of an input tape is blank. -/
theorem inputCellVal_two (x : List Symbol) :
    inputCellVal (S := S) x ⟨2, by unfold numCells; omega⟩ = .blank := by
  have hnb : ¬ Pos.IsBdry (S := S) ⟨2, by unfold numCells; omega⟩ := by
    rw [not_isBdry_iff]; simp [numCells]
  rw [inputCellVal_eq x _ hnb, if_neg (by simp)]

omit [Fintype Symbol] [Fintype State] [DecidableEq State] [DecidableEq Symbol] in
/-- Blanks propagate to the right on an input tape. -/
theorem inputCellVal_blank_mono (x : List Symbol) (p p' : Pos S) (h2 : 2 < (p : ℕ))
    (hnb' : ¬ p'.IsBdry) (hpp' : p < p') (h : inputCellVal x p = .blank) :
    inputCellVal x p' = .blank := by
  have hnb : ¬ p.IsBdry := by
    rw [not_isBdry_iff] at hnb' ⊢
    have := Fin.lt_def.mp hpp'
    omega
  rw [inputCellVal_eq x p hnb, if_pos (by omega)] at h
  rw [inputCellVal_eq x p' hnb', if_pos (by have := Fin.lt_def.mp hpp'; omega)]
  have hnone : x[(p : ℕ) - 3]? = none := by
    cases hx : x[(p : ℕ) - 3]? with
    | none => rfl
    | some s => rw [hx] at h; exact absurd h (by simp)
  rw [List.getElem?_eq_none_iff] at hnone
  rw [List.getElem?_eq_none (by have := Fin.lt_def.mp hpp'; omega)]

/-! ## Completeness: the window clauses -/

omit [Fintype Symbol] [Fintype State] in
theorem baseAssign_emitted_zero :
    baseAssign M acc (input := input) G (.emitted (0 : Fin (S + 1))) = false := by
  simp [baseAssign, outputString_zero]

/-- The bits of the window read from `f` are the values of `f` on the circuit's inputs. -/
theorem getD_winBits (f : TabVar i w Symbol State S G → Bool) (h0 : f (.emitted 0) = false)
    (t : Fin S) (js : Tape i w → Center S) (n : ℕ) :
    (winBits fun v => f (winVarOf (G := G) t js v)).getD n false = f (inpOf (G := G) t js n) := by
  unfold winBits inpOf
  by_cases h : n < winCard i w Symbol State
  · rw [dif_pos h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h)]
    simp
  · rw [dif_neg h, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using h)]
    simp [h0]

/-- The check circuit accepts every window of the run. -/
theorem chk_eval_run (hchk : IsCheckCircuit M acc chk) (t : Fin S) (js : Tape i w → Center S) :
    chk.eval (fun n => baseAssign M acc (input := input) chk.gates.length
      (inpOf (G := chk.gates.length) t js n)) = true := by
  have := hchk (fun v => baseAssign M acc (input := input) chk.gates.length
    (winVarOf (G := chk.gates.length) t js v))
  have hfun : (fun n => (winBits fun v => baseAssign M acc (input := input) chk.gates.length
      (winVarOf (G := chk.gates.length) t js v)).getD n false) =
      fun n => baseAssign M acc (input := input) chk.gates.length
        (inpOf (G := chk.gates.length) t js n) :=
    funext (getD_winBits _ (baseAssign_emitted_zero M acc : baseAssign M acc (input := input)
      chk.gates.length (.emitted (0 : Fin (S + 1))) = false) t js)
  unfold Circuit.evalBits at this
  rw [hfun] at this
  refine this.mpr ?_
  exact ⟨localCfgOf M acc (cfgAt M (input := input) t) js, funext (encode_localCfgOf M acc _ t js),
    locallyConsistent_localCfgOf M acc _ js (headsIn_cfgAt M (input := input) t (by omega))⟩

theorem windowClauses_sat (hchk : IsCheckCircuit M acc chk) (hC : chk.RefsLt) :
    (windowClauses (S := S) (i := i) (w := w) (Symbol := Symbol) (State := State) chk).Sat
      (runAssign M acc (input := input) chk) := by
  rintro c ⟨t, js, hc⟩
  refine Circuit.tseitin_sat_of_values chk hC _ _ _ ?_ ?_ c hc
  · intro g hg
    simp only [auxOf, dif_pos hg, runAssign_aux, runAssign_inpOf]
  · simp only [runAssign_inpOf]
    exact chk_eval_run M acc chk hchk t js

/-! ## Completeness: the other clauses -/

variable (s₀ s₁ : Symbol) (fixed : Fin i → Option (List Symbol))

theorem startClauses_sat (hfix : ∀ j x, fixed j = some x → input j = x) :
    (startClauses (S := S) (G := chk.gates.length) M fixed).Sat
      (runAssign M acc (input := input) chk) := by
  rintro c (((⟨d, p, rfl⟩ | ⟨q, rfl⟩) | ⟨j, x, p, v, hx, rfl⟩) | ⟨j, p, v, rfl⟩)
  · rw [unit_eval, runAssign_head]
    simp only [baseAssign]
    rw [cfgAt_zero']
    apply decide_eq_decide.mpr
    cases d with
    | inl j =>
      simp only [headCell, initCfg, startCell, Fin.ext_iff, Fin.val_one]
      push_cast; omega
    | inr j =>
      simp only [headCell, initCfg, startCell, Fin.ext_iff]
      omega
  · rw [unit_eval, runAssign_state]
    simp only [baseAssign]
    rw [cfgAt_zero']
    apply decide_eq_decide.mpr
    exact eq_comm
  · rw [unit_eval, runAssign_cell]
    simp only [baseAssign]
    rw [cfgAt_zero', cellValAt_inl, hfix j x hx]
    apply decide_eq_decide.mpr
    exact eq_comm
  · rw [unit_eval, runAssign_cell]
    simp only [baseAssign]
    rw [cfgAt_zero']
    have : cellValAt (S := S) (M.initCfg input) (.inr j) p = workCellVal₀ p := by
      unfold cellValAt workCellVal₀
      split_ifs <;> rfl
    rw [this]
    apply decide_eq_decide.mpr
    exact eq_comm

theorem freeClauses_sat (hfree : ∀ j, fixed j = none → ∀ s ∈ input j, s = s₀ ∨ s = s₁) :
    (freeClauses (S := S) (G := chk.gates.length) s₀ s₁ fixed).Sat
      (runAssign M acc (input := input) chk) := by
  rintro c (((((⟨j, p, v, hj, hb, rfl⟩ | ⟨j, p, v, hj, hnb, h0, h1, hbl, rfl⟩) | ⟨j, v, hj, rfl⟩) |
    ⟨j, p, hj, hnb, rfl⟩) | ⟨j, p, v, v', hj, hnb, hvv', rfl⟩) | ⟨j, p, p', hj, h2, hnb', hpp', rfl⟩)
  · rw [unit_eval, runAssign_cell]
    simp only [baseAssign]
    rw [cfgAt_zero', cellValAt_inl, (inputCellVal_bdry_iff _ _).mpr hb]
    apply decide_eq_decide.mpr
    exact eq_comm
  · rw [unit_eval, runAssign_cell]
    simp only [baseAssign]
    rw [cfgAt_zero', cellValAt_inl]
    apply decide_eq_false
    intro h
    rcases inputCellVal_mem (input j) p hnb with h' | ⟨k, hk, -, h'⟩
    · exact hbl (h.symm.trans h')
    · rcases hfree j hj _ (List.getElem_mem hk) with hs | hs
      · exact h0 (by rw [← h, h', hs])
      · exact h1 (by rw [← h, h', hs])
  · rw [unit_eval, runAssign_cell]
    simp only [baseAssign]
    rw [cfgAt_zero', cellValAt_inl, inputCellVal_two]
    apply decide_eq_decide.mpr
    exact eq_comm
  · rw [cl_eval]
    simp only [lit_eval_true, runAssign_cell, baseAssign]
    rw [cfgAt_zero', cellValAt_inl]
    simp only [decide_eq_true_iff]
    rcases inputCellVal_mem (input j) p hnb with h' | ⟨k, hk, -, h'⟩
    · exact Or.inr (Or.inr h')
    · rcases hfree j hj _ (List.getElem_mem hk) with hs | hs
      · exact Or.inl (by rw [h', hs])
      · exact Or.inr (Or.inl (by rw [h', hs]))
  · rw [nand2_eval]
    simp only [runAssign_cell, baseAssign]
    rw [cfgAt_zero', cellValAt_inl]
    simp only [decide_eq_true_iff]
    rintro ⟨h, h'⟩
    exact hvv' (h.symm.trans h')
  · rw [imp2_eval]
    simp only [runAssign_cell, baseAssign]
    rw [cfgAt_zero', cellValAt_inl]
    simp only [decide_eq_true_iff]
    exact inputCellVal_blank_mono (input j) p p' h2 hnb' hpp'

theorem bdryClauses_sat :
    (bdryClauses (S := S) (G := chk.gates.length) (i := i) (w := w) (Symbol := Symbol)
      (State := State)).Sat (runAssign M acc (input := input) chk) := by
  rintro c (⟨t, d, p, v, hb, rfl⟩ | ⟨t, d, p, hb, rfl⟩)
  · rw [unit_eval, runAssign_cell]
    simp only [baseAssign]
    rw [cellValAt_bdry _ _ _ hb]
    apply decide_eq_decide.mpr
    exact eq_comm
  · rw [unit_eval, runAssign_head]
    simp only [baseAssign]
    apply decide_eq_false
    intro h
    have hbd := (headsIn_cfgAt M (input := input) t (Nat.lt_succ_iff.mp t.isLt)).headCell_bounds d
    have hnc : numCells S = 2 * S + 7 := rfl
    unfold Pos.IsBdry at hb
    omega

theorem emitClauses_sat (hacc : M.outputString (M.initCfg input) S = [acc]) :
    (emitClauses (S := S) (G := chk.gates.length) (i := i) (w := w) (Symbol := Symbol)
      (State := State)).Sat (runAssign M acc (input := input) chk) := by
  rintro c (((((rfl | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩)
  · rw [unit_eval, runAssign_emitted]
    exact baseAssign_emitted_zero M acc
  · rw [cl_eval]
    simp only [lit_eval_true, lit_eval_false, runAssign_emitted, runAssign_emitOne, baseAssign,
      Fin.val_succ, Fin.val_castSucc, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
      decide_eq_true_iff, not_not]
    rw [outputString_succ']
    by_cases hA : M.outputString (M.initCfg input) t = []
    · rw [hA, List.nil_append]
      by_cases ho : M.outputSymbol (cfgAt M (input := input) t) = none
      · left; rw [ho]; rfl
      · right; right; exact (outputSymbol_of_accepting M acc (input := input) hacc t t.isLt ho).1
    · right; left; exact hA
  · rw [imp2_eval]
    simp only [runAssign_emitted, baseAssign, Fin.val_succ, Fin.val_castSucc, decide_eq_true_iff]
    intro h
    rw [outputString_succ']
    exact fun h' => h (List.append_eq_nil_iff.mp h').1
  · rw [imp2_eval]
    simp only [runAssign_emitted, runAssign_emitOne, baseAssign, Fin.val_succ,
      decide_eq_true_iff]
    intro h
    rw [outputString_succ', h]
    simp
  · rw [nand2_eval]
    simp only [runAssign_emitted, runAssign_emitOne, baseAssign, Fin.val_castSucc,
      decide_eq_true_iff]
    rintro ⟨h, h'⟩
    exact h' (outputSymbol_of_accepting M acc (input := input) hacc t t.isLt (by rw [h]; simp)).2
  · rw [unit_eval, runAssign_emitBad]
    simp only [baseAssign]
    apply decide_eq_false
    rintro ⟨h, h'⟩
    exact h' (outputSymbol_of_accepting M acc (input := input) hacc t t.isLt h).1

theorem finalClauses_sat (hacc : AcceptsIn M acc input S) :
    (finalClauses (S := S) (G := chk.gates.length) (i := i) (w := w) (Symbol := Symbol)
      (State := State)).Sat (runAssign M acc (input := input) chk) := by
  rintro c (rfl | rfl)
  · rw [unit_eval, runAssign_state]
    simp only [baseAssign, Fin.val_last]
    exact decide_eq_true hacc.1
  · rw [unit_eval, runAssign_emitted]
    simp only [baseAssign, Fin.val_last]
    apply decide_eq_true
    rw [hacc.2]
    simp

/-- **Completeness of the tableau.** The assignment of an accepting run satisfies the tableau
formula. -/
theorem tableau_sat_of_acceptsIn (hchk : IsCheckCircuit M acc chk) (hC : chk.RefsLt)
    (hfix : ∀ j x, fixed j = some x → input j = x)
    (hfree : ∀ j, fixed j = none → ∀ s ∈ input j, s = s₀ ∨ s = s₁)
    (hacc : AcceptsIn M acc input S) :
    (tableau M s₀ s₁ S fixed chk).Sat (runAssign M acc (input := input) chk) := by
  rintro c (((((hc | hc) | hc) | hc) | hc) | hc)
  · exact startClauses_sat M acc chk fixed hfix c hc
  · exact freeClauses_sat M acc chk s₀ s₁ fixed hfree c hc
  · exact bdryClauses_sat M acc chk c hc
  · exact emitClauses_sat M acc chk hacc.2 c hc
  · exact finalClauses_sat M acc chk hacc c hc
  · exact windowClauses_sat M acc chk hchk hC c hc

end

end MIPRE.TM.CookLevin

end


