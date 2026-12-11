-- Prove2me | Definitions.hex_fc.hex_10.Def_DynApproxIdx_Main_NativeInternedPassProvenance
-- name    : DynApproxIdx_Main_NativeInternedPassProvenance
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T02:32:29.644474+00:00
-- url     : https://prove2.me/theorems/fc106e8d-6580-5488-87c1-2406546bbc84
-- title:
--   Track reused source nodes through the actual native parse pass
-- statement:
--   The recompression pass preserves the named dictionary footprint below its allocation frontier while returning the exact emitted rows and vocabulary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_c6.hex_c9.Def_DynApproxIdx_Main_NativeInternedParsePass
import Definitions.hex_c4.hex_41.Def_DynApproxIdx_Main_NativeNumericBatchProvenance

namespace DynApproxIdx.Main.NativeInternedPassProvenance
open OrderedNameTable MeasuredSequence NumericParsePass NativeNumericFormation NativeNumericBatch SignatureArena NativeOrderedLookup RangeTree.RAM
open DynBrooks
open NativeInternedParsePass (Before After work symbols spans registers)
open SignatureProvenance (optional)

def Origin (top : ℕ) (mode : Pass) (side : ℕ→Bool) (xs : List ℕ) (t : Table) (s d : NatState) : Prop :=
  ∀j,j∈optional d 50 (pack t (items mode side xs)).2 → j < top → j∈optional s 50 t

def Pure : Prop :=
  (∀ (R B top src last : ℕ) (w : ℕ→ℕ) (side : ℕ→Bool) (mode : Pass) (xs : List ℕ) (t : Table) (s : NatState),
    Before R B top src last w side xs t s → valid t →
    ∃ (cost words : ℕ) (d : NatState),cost≤work (count t+xs.length) xs.length ∧ words≤wordCharge (count t+xs.length)*xs.length ∧
      BEval R (NativeInternedParsePass.program mode) s cost d ∧ d.input=s.input ∧ d.output=s.output ∧ After R B top last w side mode xs t words d ∧
      valid (pack t (items mode side xs)).2 ∧ Origin top mode side xs t s d ∧ ∀j,j∉registers → (j<top ∨ top+words≤j) → (j<d.mem 61 ∨ last≤j) → d.mem j=s.mem j) ∧ ∀ mode,(NativeInternedParsePass.program mode).room

/-- The same immutable global vocabulary interprets the input and extends to
every output handle. Each physical record carries its actual original-letter
width, including arbitrarily long runs. -/
def Spec : Prop :=
  ∀ (σ bits B top src last : ℕ) (w : ℕ→ℕ) (side : ℕ→Bool) (mode : Pass) (xs : List ℕ) (t : Table)
    (L ss : List ParseSymbol) (S : Finset ParseSymbol) (P : Program) (ω : ℕ → BitVec bits) (pc : ℕ) (c : Config bits),
    let cmd:=NativeInternedParsePass.program mode
    (8*(cmd.degree+1))*Nat.clog 2 (σ+3) ≤ bits → c.pc=pc → At P pc (cmd.emit.code pc) →
    Before (cap σ) B top src last w side xs t (observe c) → models t L → spells L xs ss →
    (∀ i a,L[i]?=some a → w i=a.spell.length) → (mode=Pass.pairs → ∀ i a,L[i]?=some a → (side i=true ↔ a∈S)) →
    let rows:=items mode side xs
    let N:=count t+xs.length
    ∃ (steps words : ℕ) (L' : List ParseSymbol),steps≤(cmd.emit.size+2)*work N xs.length ∧ words≤wordCharge N*xs.length ∧
      let out:=run P ω c steps
      out.pc=pc+cmd.emit.size ∧ After (cap σ) B top last w side mode xs t words (observe out) ∧
      L <+: L' ∧ models (pack t rows).2 L' ∧ spells L' (pack t rows).1 (symbols mode S ss) ∧ L'.length≤L.length+xs.length ∧
      spans w rows (symbols mode S ss) ∧ Origin top mode side xs t (observe c) (observe out) ∧ out.input=c.input ∧ out.output=c.output ∧
      (∀ j,Outside 64 j → j∉registers → (j<top ∨ top+words≤j) → (j<(out.mem 61).toNat ∨ last≤j) → out.mem j=c.mem j) ∧
      (∀ j,j<steps → pc ≤ (run P ω c j).pc ∧ (run P ω c j).pc<pc+cmd.emit.size ∧ ¬ IsCompleted P (run P ω c j)) ∧
      ∀ j ≤ steps, (run P ω c j).coinPos=c.coinPos ∧ usedCells (run P ω c j)≤usedCells c+j

end DynApproxIdx.Main.NativeInternedPassProvenance


