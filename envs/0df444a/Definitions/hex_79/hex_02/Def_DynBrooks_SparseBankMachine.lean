-- Prove2me | Definitions.hex_79.hex_02.Def_DynBrooks_SparseBankMachine
-- name    : DynBrooks_SparseBankMachine
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T13:40:24.302524+00:00
-- url     : https://prove2.me/theorems/7902a534-8e25-58e8-b778-dec39a22ed95
-- title:
--   Finite programs over independently addressed sparse word banks
-- statement:
--   A direct word machine has a finite core register set and statically named sparse banks. The banks support full-width indexed reads and writes, occupancy counts and the removal of one least occupied slot. Runs use the original sequential coins and blocking input convention. Space is the number of nonzero bank cells, recorded throughout each operation.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Sparse-bank intermediate machine for running and retiring the independent source instances from Appendix A.

import Definitions.hex_60.hex_b1.Def_DynApproxIdx_Main_Run

namespace DynBrooks

/-- A statically known virtual address, or a full-width address held in a core register. -/
inductive BankKey where
  | lit (address : ℕ)
  | reg (index : ℕ)
  deriving DecidableEq

/-- Direct core instructions and operations on a statically named sparse bank. The
core has the word-RAM's blocking input, append-only output and sequential coins.
Popping removes the smallest occupied key, and takes one abstract step per slot. -/
inductive BankInstr where
  | core (instruction : Instr)
  | fetch (bank : ℕ) (key : BankKey) (dst : ℕ)
  | put (bank : ℕ) (key : BankKey) (src : ℕ)
  | count (bank dst : ℕ)
  | pop (bank : ℕ)
  deriving DecidableEq

abbrev BankProgram := List BankInstr

/-- Indirect word accesses in a banked program go through its sparse banks. -/
def BankProgram.direct (L : BankProgram) : Prop :=
  ∀ i j, BankInstr.core (.load i j) ∉ L ∧ BankInstr.core (.store i j) ∉ L

structure BankConfig (w : ℕ) where
  cpu : Config w
  cells : (ℕ × ℕ) →₀ BitVec w

def BankKey.eval {w : ℕ} (cpu : Config w) : BankKey → ℕ
  | .lit a => a
  | .reg i => (cpu.mem i).toNat

def BankInstr.coreOpcode : BankInstr → Instr
  | .core i => i
  | _ => .halt

def bankKeys {w : ℕ} (c : BankConfig w) (b : ℕ) : Finset ℕ :=
  (c.cells.support.filter (fun x => x.1 = b)).image Prod.snd

noncomputable def bankStep {w : ℕ} (L : BankProgram) (ω : ℕ → BitVec w) (c : BankConfig w) :
    BankConfig w :=
  match L[c.cpu.pc]? with
  | none => c
  | some (.core _) => {c with cpu := step (L.map BankInstr.coreOpcode) ω c.cpu}
  | some (.fetch b key dst) => {c with cpu := c.cpu.assign dst (c.cells (b,key.eval c.cpu))}
  | some (.put b key src) =>
    ⟨{c.cpu with pc:=c.cpu.pc+1},c.cells.update (b,key.eval c.cpu) (c.cpu.mem src)⟩
  | some (.count b dst) => {c with cpu := c.cpu.assign dst (BitVec.ofNat w (bankKeys c b).card)}
  | some (.pop b) =>
    let keys := bankKeys c b
    ⟨{c.cpu with pc:=c.cpu.pc+1},if h : keys.Nonempty then c.cells.erase (b,keys.min' h) else c.cells⟩

noncomputable def bankRun {w : ℕ} (L : BankProgram) (ω : ℕ → BitVec w) (c : BankConfig w)
    (n : ℕ) : BankConfig w := (bankStep L ω)^[n] c

def BankCompleted {w : ℕ} (L : BankProgram) (c : BankConfig w) : Prop :=
  (∃ i, L[c.cpu.pc]? = some (.core (.read i))) ∧ c.cpu.input = []

open Classical in
noncomputable def bankComplete {w : ℕ} (L : BankProgram) (ω : ℕ → BitVec w) (c : BankConfig w) :
    Option (BankConfig w) :=
  if h : ∃ n, BankCompleted L (bankRun L ω c n) then some (bankRun L ω c (Nat.find h)) else none

def bankFeed {w : ℕ} (c : BankConfig w) (inp : List ℕ) : BankConfig w :=
  {c with cpu:=feed c.cpu inp}

def bankInit (w : ℕ) (inp : List ℕ) : BankConfig w := ⟨DynApproxIdx.Main.initConfig w inp,0⟩

noncomputable def bankStateFrom {w : ℕ} (L : BankProgram) (ω : ℕ → BitVec w) :
    Option (BankConfig w) → List (List ℕ) → Option (BankConfig w)
  | none, _ => none
  | some c, [] => some c
  | some c, op::ops => bankStateFrom L ω (bankComplete L ω (bankFeed c op)) ops

noncomputable def bankStart {w : ℕ} (L : BankProgram) (ω : ℕ → BitVec w) (inp : List ℕ)
    (ops : List (List ℕ)) : ℕ → Option (BankConfig w)
  | 0 => some (bankInit w inp)
  | i+1 =>
    match bankStateFrom L ω (bankComplete L ω (bankInit w inp)) (ops.take i),ops[i]? with
    | some c,some x => some (bankFeed c x)
    | _,_ => none

noncomputable def bankOutput {w : ℕ} (L : BankProgram) (ω : ℕ → BitVec w)
    (inp : List ℕ) (ops : List (List ℕ)) (j : ℕ) : Option (List ℕ) := do
  let c ← bankStart L ω inp ops j
  let d ← bankComplete L ω c
  return d.cpu.output.drop c.cpu.output.length

/-- First completion within T banked instructions. S bounds the number of occupied
bank cells at each intervening state. A direct program has finitely many core registers
independent of width and input. -/
def BankWithin {w : ℕ} (L : BankProgram) (ω : ℕ → BitVec w) (inp : List ℕ) (ops : List (List ℕ))
    (j : ℕ) (T S : ℝ) : Prop :=
  ∃ c r, bankStart L ω inp ops j = some c ∧ BankCompleted L (bankRun L ω c r) ∧
    (∀ a < r, ¬ BankCompleted L (bankRun L ω c a)) ∧ (r : ℝ) ≤ T ∧
    ∀ a ≤ r, ((bankRun L ω c a).cells.support.card : ℝ) ≤ S

/-- A bound on the occupied cells at every reachable tick up to operation j, including
the operation's first completed state and all finite partial runs that have not completed. -/
def BankTrace {w : ℕ} (L : BankProgram) (ω : ℕ → BitVec w) (inp : List ℕ) (ops : List (List ℕ))
    (j : ℕ) (bound : ℕ → ℕ → Prop) : Prop :=
  ∀ i ≤ j, ∀ c, bankStart L ω inp ops i = some c → ∀ r,
    (∀ a < r, ¬ BankCompleted L (bankRun L ω c a)) → bound i (bankRun L ω c r).cells.support.card

end DynBrooks


