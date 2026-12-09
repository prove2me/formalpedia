-- Prove2me | Definitions.hex_c6.hex_c9.Def_DynApproxIdx_Main_NativeInternedParsePass
-- name    : DynApproxIdx_Main_NativeInternedParsePass
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T20:07:18.766013+00:00
-- url     : https://prove2.me/theorems/c6c964a9-4892-56ba-ac89-ce794e793c7b
-- title:
--   Physical run and half passes with canonical output IDs and raw spelling widths
-- statement:
--   The native procedure consumes the changed tokens with their canonical identifiers, raw widths, and current partition bits. It computes exactly RunCompress or HalfCompress, extends the same symbolic vocabulary to all output IDs, and writes each original-letter spelling length into its compact row. Inserting m changed tokens uses O(m log²(N+2)) instructions and arena words, where N is the old dictionary population plus m. No random word or external stream is consumed by the fixed command. The physical result includes its persistent dictionary root, descriptor range, and explicit frame, program-counter, and prefix support-space bounds.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, bounded-word execution of locally maintained recompression passes.

import Definitions.hex_1c.hex_a4.Def_DynApproxIdx_Main_NativeNumericBatch

namespace DynApproxIdx.Main.NativeInternedParsePass
open OrderedNameTable MeasuredSequence NumericParsePass NativeNumericFormation NativeNumericBatch SignatureArena NativeOrderedLookup RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open DynBrooks

def program (mode : Pass) := Cmd.seq (NativeNumericFormation.program mode) (.seq (.set 61 (reg 59)) fill)
def work (N m : ℕ) := (stepCharge N+16)*m+3
def registers := insert 57 (insert 61 fillRegs)
def symbols (mode : Pass) (S : Finset ParseSymbol) (ss : List ParseSymbol) := match mode with | .runs => runLevel ss | .pairs => halfLevel S ss
def spans (width : ℕ→ℕ) (rows : List Item) (ss : List ParseSymbol) := List.Forall₂ (fun row a => (descriptor width row)[4]! = a.spell.length) rows ss

def Before (R B top src last : ℕ) (w : ℕ→ℕ) (side : ℕ→Bool) (xs : List ℕ) (t : Table) (s : NatState) : Prop :=
  let n:=xs.length
  let N:=count t+n
  B^3<R ∧ B<R ∧ 2<B ∧ n<B ∧ (∀x∈xs,x<B) ∧ mass w xs<R ∧ N+1<R ∧ 128 ≤ top ∧
  top+wordCharge N*n<src ∧ src+9*n≤last ∧ last<R ∧ s.mem 1=B ∧ s.mem 6=top ∧
  s.mem 58=src ∧ s.mem 57=src+3*n ∧ s.mem 59=last ∧ s.mem 60=last ∧
  optionPlaced B R top s 50 t ∧ wordsAt s.mem src (source w side xs)

def After (R B top last : ℕ) (w : ℕ→ℕ) (side : ℕ→Bool) (mode : Pass) (xs : List ℕ) (t : Table) (words : ℕ) (d : NatState) : Prop :=
  let rows:=items mode side xs
  d.mem 6=top+words ∧ d.mem 59=last ∧ d.mem 61+6*rows.length=last ∧
  optionPlaced B R (top+words) d 50 (pack t rows).2 ∧ wordsAt d.mem (d.mem 61) (named w t rows)

def NativeInternedPassSpec : Prop :=
  (∀ (R B top src last : ℕ) (w : ℕ→ℕ) (side : ℕ→Bool) (mode : Pass) (xs : List ℕ) (t : Table) (s : NatState),
    Before R B top src last w side xs t s → valid t →
    ∃ (cost words : ℕ) (d : NatState),cost≤work (count t+xs.length) xs.length ∧ words≤wordCharge (count t+xs.length)*xs.length ∧
      BEval R (program mode) s cost d ∧ d.input=s.input ∧ d.output=s.output ∧ After R B top last w side mode xs t words d ∧
      valid (pack t (items mode side xs)).2 ∧ ∀j,j∉registers → (j<top ∨ top+words≤j) → (j<d.mem 61 ∨ last≤j) → d.mem j=s.mem j) ∧ ∀ mode,(program mode).room

/-- The same immutable global vocabulary interprets the input and extends to
every output handle. Each physical record carries its actual original-letter
width, including arbitrarily long runs. -/
def RawInternedPassSpec : Prop :=
  ∀ (σ bits B top src last : ℕ) (w : ℕ→ℕ) (side : ℕ→Bool) (mode : Pass) (xs : List ℕ) (t : Table)
    (L ss : List ParseSymbol) (S : Finset ParseSymbol) (P : Program) (ω : ℕ → BitVec bits) (pc : ℕ) (c : Config bits),
    let cmd:=program mode
    (8*(cmd.degree+1))*Nat.clog 2 (σ+3) ≤ bits → c.pc=pc → At P pc (cmd.emit.code pc) →
    Before (cap σ) B top src last w side xs t (observe c) → models t L → spells L xs ss →
    (∀ i a,L[i]?=some a → w i=a.spell.length) → (mode=Pass.pairs → ∀ i a,L[i]?=some a → (side i=true ↔ a∈S)) →
    let rows:=items mode side xs
    let N:=count t+xs.length
    ∃ (steps words : ℕ) (L' : List ParseSymbol),steps≤(cmd.emit.size+2)*work N xs.length ∧ words≤wordCharge N*xs.length ∧
      let out:=run P ω c steps
      out.pc=pc+cmd.emit.size ∧ After (cap σ) B top last w side mode xs t words (observe out) ∧
      L <+: L' ∧ models (pack t rows).2 L' ∧ spells L' (pack t rows).1 (symbols mode S ss) ∧ L'.length≤L.length+xs.length ∧
      spans w rows (symbols mode S ss) ∧ out.input=c.input ∧ out.output=c.output ∧
      (∀ j,Outside 64 j → j∉registers → (j<top ∨ top+words≤j) → (j<(out.mem 61).toNat ∨ last≤j) → out.mem j=c.mem j) ∧
      (∀ j,j<steps → pc ≤ (run P ω c j).pc ∧ (run P ω c j).pc<pc+cmd.emit.size ∧ ¬ IsCompleted P (run P ω c j)) ∧
      ∀ j ≤ steps, (run P ω c j).coinPos=c.coinPos ∧ usedCells (run P ω c j)≤usedCells c+j

end DynApproxIdx.Main.NativeInternedParsePass


