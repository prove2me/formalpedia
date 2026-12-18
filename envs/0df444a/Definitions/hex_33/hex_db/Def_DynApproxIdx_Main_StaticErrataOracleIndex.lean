-- Prove2me | Definitions.hex_33.hex_db.Def_DynApproxIdx_Main_StaticErrataOracleIndex
-- name    : DynApproxIdx_Main_StaticErrataOracleIndex
-- status  : Definition
-- author  : @pcharalampo
-- created : 2026-12-17T23:01:05.278477+00:00
-- url     : https://prove2.me/theorems/33db18cf-5fbe-5afc-9e6f-661a44455a1b
-- title:
--   Operational contract for the static one-sided errata terminal index
-- statement:
--   A deterministic word RAM with three corpus oracles executes preprocessing and repeated static prefix queries. The contract uses an explicit terminal-label array and actual emitted rank intervals, together with exact prefix-match and multiplicity semantics, a return frame, and bounds on native-oracle steps and occupied cells. Query inputs consist of immutable corpus handles.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, manuscript Section 7, Fact fct:kerrata_props and Remark static_improvement (s7_dynamic_errata.tex, lines 50–69 and 216–228). Auxiliary construction for the private index service, https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b.

import Definitions.hex_2a.hex_ca.Def_DynApproxIdx_Main_DynamicPairedErrataReduction
import Definitions.hex_60.hex_b1.Def_DynApproxIdx_Main_Run
import Definitions.hex_57.hex_d5.Def_DynApproxIdx_Main_ErrataDivergence

namespace DynApproxIdx.Main.StaticErrataOracleIndex

open DynBrooks
open ErrataDivergence (Word lcp)
open PairedStaticRectangles (Interval selected sideHit)
open PairedResources (F duplicates)

/-- Rows contain the output identifier and the immutable corpus handle. -/
abbrev Dictionary := List (ℕ × ℕ)
abbrev Corpus := Array Word

/-- An oracle instruction returns only a length, letter, or common-prefix length.
All other steps execute an ordinary word-RAM instruction. -/
inductive Instruction where
  | word (i : DynBrooks.Instr)
  | length (dst handle : ℕ)
  | letter (dst handle offset : ℕ)
  | lce (dst first firstOffset second secondOffset : ℕ)

abbrev OracleProgram := List Instruction

def wordAt (corpus : Corpus) (handle : ℕ) : Word := corpus[handle]?.getD []

def underlying : Instruction → DynBrooks.Instr
  | .word i => i
  | _ => .halt

def step (P : OracleProgram) (corpus : Corpus) {w : ℕ} (x : Config w) : Config w :=
  match P[x.pc]? with
  | some (.length d h) => x.assign d (BitVec.ofNat w (wordAt corpus (x.mem h).toNat).length)
  | some (.letter d h i) =>
      x.assign d (BitVec.ofNat w ((wordAt corpus (x.mem h).toNat)[(x.mem i).toNat]?.getD 0))
  | some (.lce d h i h' i') =>
      x.assign d (BitVec.ofNat w (lcp ((wordAt corpus (x.mem h).toNat).drop (x.mem i).toNat)
        ((wordAt corpus (x.mem h').toNat).drop (x.mem i').toNat)))
  | _ => DynBrooks.step (P.map underlying) (fun _ => 0) x

def run (P : OracleProgram) (corpus : Corpus) {w : ℕ} (x : Config w) (t : ℕ) : Config w :=
  (step P corpus)^[t] x

def Completed (P : OracleProgram) {w : ℕ} (x : Config w) : Prop :=
  x.input = [] ∧ ∃ r, P[x.pc]? = some (.word (.read r))

def CompletesAt (P : OracleProgram) (corpus : Corpus) {w : ℕ} (x : Config w) (t : ℕ) : Prop :=
  Completed P (run P corpus x t) ∧ ∀ j < t, ¬ Completed P (run P corpus x j)

def Valid (N alphabet : ℕ) (corpus : Corpus) (db : Dictionary) : Prop :=
  corpus.size ≤ N ∧ (corpus.toList.map List.length).sum ≤ N ∧
  (∀ s ∈ corpus.toList, ∀ a ∈ s, a ≤ alphabet) ∧ db.length ≤ N ∧
  (db.map Prod.fst).Nodup ∧ ∀ row ∈ db, row.1 ≤ alphabet ∧ row.2 < corpus.size

/-- Build first reads the scale, threshold, mode, dictionary size and its
two-word identifier/handle records. A query consumes just one corpus handle. -/
def buildInput (N k : ℕ) (edit : Bool) (db : Dictionary) : List ℕ :=
  [N, k, if edit then 1 else 0, db.length] ++ db.flatMap (fun row => [row.1,row.2])

/-- All terminal lists are concatenated. Cell 128 contains their total size
and cells starting at 129 hold the successive labels. -/
def terminalTable {w : ℕ} (x : Config w) : List ℕ :=
  (List.range (x.mem 128).toNat).map fun j => (x.mem (129+j)).toNat

def terminalRanks (labels : List ℕ) : PairedStaticRectangles.Ranks := fun id =>
  (List.range labels.length).filter fun j => decide (labels[j]? = some id)

def prefixMatches (edit : Bool) (k : ℕ) (p text : Word) : Prop :=
  if edit then 0 ∈ PMEdits.Main.Occ k p text else 0 ∈ OccH k p text

def encode (ranges : List Interval) : List ℕ := ranges.flatMap fun q => [q.1,q.2]

def Answer (edit : Bool) (k : ℕ) (p : Word) (corpus : Corpus) (db : Dictionary)
    (labels : List ℕ) (ranges : List Interval) : Prop :=
  (∀ q ∈ ranges, q.1 ≤ q.2 ∧ q.2 < labels.length) ∧
  (∀ id, sideHit ranges (terminalRanks labels id) ↔
    ∃ h, (id,h) ∈ db ∧ prefixMatches edit k p (wordAt corpus h)) ∧
  ∀ id, (selected ranges (terminalRanks labels id)).length ≤ duplicates edit k

/-- The answer comes from an actual linked execution and is decoded against
the terminal table established during preprocessing. No raw pattern is read. -/
def Query (P : OracleProgram) (corpus : Corpus) (db : Dictionary) (k : ℕ) (edit : Bool)
    {w : ℕ} (ready : Config w) (S B : ℝ) : Prop :=
  ∀ h < corpus.size, ∀ x : Config w, x.pc = ready.pc → x.input = [] →
    (∀ j ≥ 128, x.mem j = ready.mem j) →
    let start := feed x [h]
    ∃ t ranges, CompletesAt P corpus start t ∧ (t : ℝ) ≤ B ∧ (ranges.length : ℝ) ≤ B ∧
      (∀ j ≤ t, LeReal (usedCells (run P corpus start j)) S) ∧
      let y := run P corpus start t
      y.pc = ready.pc ∧ y.output = x.output ++ encode ranges ∧
      (∀ j ≥ 128, y.mem j = ready.mem j) ∧
      Answer edit k (wordAt corpus h) corpus db (terminalTable ready) ranges

/-- Uniform static construction and repeated queries on the resulting
readonly heap, with actual oracle-machine step and occupied-cell bounds. -/
def Realizes (P : OracleProgram) (c A : ℝ) (e d : ℕ) : Prop :=
  1 ≤ c ∧ 0 < A ∧ 1 ≤ d ∧
  ∀ (N alphabet k : ℕ) (edit : Bool) (corpus : Corpus) (db : Dictionary),
    2 ≤ N → k ≤ Nat.log 2 N → Valid N alphabet corpus db →
    ∀ w : ℕ, d * Nat.clog 2 (N+alphabet+3) ≤ w →
    let L := Real.logb 2 N
    let B := A * F c L k * L^e
    let S := (db.length+1 : ℕ) * B
    let init := initConfig w (buildInput N k edit db)
    ∃ t, CompletesAt P corpus init t ∧ (t : ℝ) ≤ S ∧
      (∀ j ≤ t, LeReal (usedCells (run P corpus init j)) S) ∧
      let ready := run P corpus init t
      ready.output = [] ∧
      (∀ id ∈ terminalTable ready, ∃ h, (id,h) ∈ db) ∧
      (∀ id, ((terminalRanks (terminalTable ready) id).length : ℝ) ≤ B) ∧
      Query P corpus db k edit ready S B

end DynApproxIdx.Main.StaticErrataOracleIndex


