-- Prove2me | Definitions.hex_86.hex_32.Def_DynApproxIdx_Main_NativeWeightedRunFormation
-- name    : DynApproxIdx_Main_NativeWeightedRunFormation
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T11:16:46.761504+00:00
-- url     : https://prove2.me/theorems/86323f45-a0df-5188-ae7c-d2a0de35a56a
-- title:
--   Run descriptors for buffers with compact symbol multiplicities
-- statement:
--   The RAM consumes triples of a canonical symbol identifier, its original-letter width, and a positive multiplicity. It emits the six-word descriptors of run compression on the entire expanded sequence, in order, within sixteen steps per input block plus one. It preserves the input and output tapes and memory outside two cursors and the occupied destination records.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Substring fringe recompression on a shared parse, run passes.

import Definitions.hex_df.hex_ec.Def_DynApproxIdx_Main_NativeNumericFormation

namespace DynApproxIdx.Main.NativeWeightedRunFormation
open NumericParsePass NativeNumericFormation SignatureArena RangeTree.RAM
open RangeTree.RAM.Expr (reg)

abbrev Block := ℕ × ℕ
def expand (bs : List Block) : List ℕ := bs.flatMap (fun b => List.replicate b.2 b.1)
def blockWords (width : ℕ → ℕ) (bs : List Block) := bs.flatMap (fun b => [b.1,width b.1,b.2])
def fields : List Expr := [1,cell 57 0,cell 57 2,cell 57 1,cell 57 2 * cell 57 1,0]
def grow := Cmd.seq (.store (pointer 59 2) (cell 59 2+cell 57 2)) (.store (pointer 59 4) (cell 59 4+cell 57 2 * cell 57 1))
def visit := Cmd.ifLt (reg 59) (reg 60)
  (.ifLt (cell 57 0) (cell 59 1) (prepend fields)
     (.ifLt (cell 59 1) (cell 57 0) (prepend fields) grow)) (prepend fields)
def scanBlocks := Cmd.whileLt (reg 58) (reg 57) (.seq (.set 57 (reg 57-3)) visit)

def WeightedSpec : Prop :=
  (∀ (R src last : ℕ) (width : ℕ → ℕ) (bs : List Block) (s : NatState),
    128 ≤ src → src+9*bs.length≤last → last<R → (expand bs).length<R → mass width (expand bs)<R →
    (∀ b∈bs,0<b.2 ∧ b.1<R) →
    s.mem 58=src → s.mem 57=src+3*bs.length → s.mem 59=last → s.mem 60=last →
    wordsAt s.mem src (blockWords width bs) →
    ∃ (cost : ℕ) (d : NatState),cost≤16*bs.length+1 ∧ BEval R scanBlocks s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 57=src ∧
      d.mem 59+6*(runItems (expand bs)).length=last ∧ wordsAt d.mem (d.mem 59) (records width (runItems (expand bs))) ∧
      ∀ j,j≠57 → j≠59 → (j<d.mem 59 ∨ last≤j) → d.mem j=s.mem j) ∧ scanBlocks.room

end DynApproxIdx.Main.NativeWeightedRunFormation


