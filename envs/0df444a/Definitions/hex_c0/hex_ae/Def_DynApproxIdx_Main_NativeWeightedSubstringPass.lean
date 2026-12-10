-- Prove2me | Definitions.hex_c0.hex_ae.Def_DynApproxIdx_Main_NativeWeightedSubstringPass
-- name    : DynApproxIdx_Main_NativeWeightedSubstringPass
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T13:45:28.937488+00:00
-- url     : https://prove2.me/theorems/c0aefe36-2e63-5a1e-8608-03afca6068ba
-- title:
--   Shared-vocabulary substring run passes from weighted identifiers
-- statement:
--   Given a fringe of b weighted identifiers, a fixed word-RAM program computes exactly the canonical identifiers and spelling widths of the run-compressed expanded fringe. Its vocabulary extends the original one by at most b names and its work and allocation are bounded by b times a squared logarithm of the original vocabulary size plus b, independent of the total expanded length.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Substring views and run recompression using a shared parse vocabulary.

import Definitions.hex_c6.hex_c9.Def_DynApproxIdx_Main_NativeInternedParsePass
import Definitions.hex_86.hex_32.Def_DynApproxIdx_Main_NativeWeightedRunFormation

namespace DynApproxIdx.Main.NativeWeightedSubstringPass
open OrderedNameTable MeasuredSequence NumericParsePass NativeNumericFormation NativeNumericBatch SignatureArena NativeOrderedLookup RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open DynBrooks

open NativeInternedParsePass NativeWeightedRunFormation
def weightedProgram := Cmd.seq scanBlocks (.seq (.set 61 (reg 59)) fill)

def Entry (R B top src last : ℕ) (w : ℕ→ℕ) (bs : List NativeWeightedRunFormation.Block) (t : Table) (s : NatState) : Prop :=
  let n:=bs.length
  let N:=count t+n
  B^3<R ∧ B<R ∧ 2<B ∧ (expand bs).length<B ∧ (∀b∈bs,0<b.2 ∧ b.1<B) ∧ mass w (expand bs)<R ∧ N+1<R ∧ 128 ≤ top ∧
  top+wordCharge N*n<src ∧ src+9*n≤last ∧ last<R ∧ s.mem 1=B ∧ s.mem 6=top ∧
  s.mem 58=src ∧ s.mem 57=src+3*n ∧ s.mem 59=last ∧ s.mem 60=last ∧
  optionPlaced B R top s 50 t ∧ wordsAt s.mem src (blockWords w bs)

def NaturalSpec : Prop :=
  (∀ (R B top src last : ℕ) (w : ℕ→ℕ) (bs : List NativeWeightedRunFormation.Block) (t : Table) (s : NatState),
    Entry R B top src last w bs t s → valid t →
    ∃ (cost words : ℕ) (d : NatState),cost≤work (count t+bs.length) bs.length ∧ words≤wordCharge (count t+bs.length)*bs.length ∧
      BEval R weightedProgram s cost d ∧ d.input=s.input ∧ d.output=s.output ∧ After R B top last w (fun _ => false) .runs (expand bs) t words d ∧
      valid (pack t (runItems (expand bs))).2 ∧ ∀j,j∉registers → (j<top ∨ top+words≤j) → (j<d.mem 61 ∨ last≤j) → d.mem j=s.mem j) ∧ weightedProgram.room

/-- The same immutable global vocabulary interprets the input and extends to
every output handle. Each physical record carries its actual original-letter
width, including arbitrarily long runs. -/
def PhysicalSpec : Prop :=
  ∀ (σ bits B top src last : ℕ) (w : ℕ→ℕ) (bs : List NativeWeightedRunFormation.Block) (t : Table)
    (L ss : List ParseSymbol) (P : Program) (ω : ℕ → BitVec bits) (pc : ℕ) (c : Config bits),
    let cmd:=weightedProgram
    (8*(cmd.degree+1))*Nat.clog 2 (σ+3) ≤ bits → c.pc=pc → At P pc (cmd.emit.code pc) →
    Entry (cap σ) B top src last w bs t (observe c) → models t L → spells L (expand bs) ss →
    (∀ i a,L[i]?=some a → w i=a.spell.length) →
    let rows:=runItems (expand bs)
    let N:=count t+bs.length
    ∃ (steps words : ℕ) (L' : List ParseSymbol),steps≤(cmd.emit.size+2)*work N bs.length ∧ words≤wordCharge N*bs.length ∧
      let out:=run P ω c steps
      out.pc=pc+cmd.emit.size ∧ After (cap σ) B top last w (fun _ => false) .runs (expand bs) t words (observe out) ∧
      L <+: L' ∧ models (pack t rows).2 L' ∧ spells L' (pack t rows).1 (runLevel ss) ∧ L'.length≤L.length+bs.length ∧
      spans w rows (runLevel ss) ∧ out.input=c.input ∧ out.output=c.output ∧
      (∀ j,Outside 64 j → j∉registers → (j<top ∨ top+words≤j) → (j<(out.mem 61).toNat ∨ last≤j) → out.mem j=c.mem j) ∧
      (∀ j,j<steps → pc ≤ (run P ω c j).pc ∧ (run P ω c j).pc<pc+cmd.emit.size ∧ ¬ IsCompleted P (run P ω c j)) ∧
      ∀ j ≤ steps, (run P ω c j).coinPos=c.coinPos ∧ usedCells (run P ω c j)≤usedCells c+j

end DynApproxIdx.Main.NativeWeightedSubstringPass


