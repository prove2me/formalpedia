-- Prove2me | Definitions.hex_dd.hex_07.Def_DynApproxIdx_Main_NativeRefreshFringeWidths
-- name    : DynApproxIdx_Main_NativeRefreshFringeWidths
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:44:32.853591+00:00
-- url     : https://prove2.me/theorems/dd077b9c-5514-593b-a0cf-0ab71aafa20a
-- title:
--   Width table refresh from both compressed substring fringes
-- statement:
--   Given the two compact output slabs of a physical substring layer, a word RAM visits each descriptor, stores its original-letter width at the corresponding canonical name, and keeps both slabs intact. The pass establishes the width invariant for the whole extended vocabulary in three steps per output row plus seven fixed steps.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Canonical symbol widths during substring recompression.

import Definitions.hex_be.hex_fb.Def_DynApproxIdx_Main_NativeFringeLayerController
import Definitions.hex_07.hex_bb.Def_DynApproxIdx_Main_NativePatchRelay

namespace DynApproxIdx.Main.NativeRefreshFringeWidths
open SignatureArena RangeTree.RAM NativeContextRead NativeFringeLayerController NativeFragmentEndpoint NativeParseInfo
open NativeSubstringArmExecution NumericParsePass NativeNumericFormation NativeNumericBatch NativeOrderedLookup SubstringFringeView
open RangeTree.RAM.Expr (reg)

def step := Cmd.seq (.store (reg 47+cell 59 5) (cell 59 4)) (.set 59 (reg 59+6))
def scan := Cmd.whileLt (reg 59) (reg 60) step
def runSlab (slot : ℕ) := Cmd.seq (.set 59 (cell 63 slot))
  (.seq (.set 60 (reg 59+6*cell 63 (slot+1))) scan)
def program := Cmd.seq (.set 47 (cell 63 0)) (.seq (runSlab 9) (runSlab 7))
def touched : Finset ℕ := {47,59,60}
def outside (p n i : ℕ) := i<p ∨ p+n ≤ i
def separate (p n q m : ℕ) := p+n ≤ q ∨ q+m ≤ p
def fits (R wb N : ℕ) (b : Slab) := 128 ≤ b.start ∧ b.start+6*b.rows.length<R ∧ separate b.start (6*b.rows.length) wb N
def Spec := (∀ (R wb top words : ℕ) (a : Invocation) (v : View) (s : NatState) (L : List ParseSymbol) (t : OrderedNameTable.Table) (l r : Slab),
    Outputs a top words R v s L t l r → NativePatchRelay.widthPlane wb s.mem a.vocab →
    128 ≤ wb → wb+L.length<R → 128 ≤ a.header → a.header+11<R → separate a.header 11 wb L.length →
    fits R wb L.length l → fits R wb L.length r →
    s.mem 63=a.header → s.mem a.header=wb → (∀x∈v.left++v.right,x.spell.length<R) →
    ∃ d : NatState,BEval R program s (3*(v.left.length+v.right.length)+7) d ∧
      NativePatchRelay.widthPlane wb d.mem L ∧ l.stored d.mem L v.left ∧ r.stored d.mem L v.right ∧
      d.input=s.input ∧ d.output=s.output ∧
      ∀i,i∉touched → (∀id∈(pack l.table l.rows).1++(pack r.table r.rows).1,i≠wb+id) → d.mem i=s.mem i) ∧ program.room
end DynApproxIdx.Main.NativeRefreshFringeWidths


