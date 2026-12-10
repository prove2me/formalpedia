-- Prove2me | Definitions.hex_dc.hex_96.Def_DynApproxIdx_Main_NativePartitionArmArguments
-- name    : DynApproxIdx_Main_NativePartitionArmArguments
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:42:11.197125+00:00
-- url     : https://prove2.me/theorems/dc96a386-c2ab-536f-8f85-eb5fe92b273f
-- title:
--   Load compact partition preparation operands from a serialized fringe job
-- statement:
--   A thirteen-instruction loader reads the existing job record and its control header. It supplies both fringe buffers, clipped endpoints and the width and side-plane bases to the packet builder. The temporary cache journal cursor survives.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Physical composition of random partition preparation and substring recompression.

import Definitions.hex_86.hex_c3.Def_DynApproxIdx_Main_NativePreparePartitionPlane
import Definitions.hex_f5.hex_05.Def_DynApproxIdx_Main_NativeSubstringArmExecution

namespace DynApproxIdx.Main.NativePartitionArmArguments
open RangeTree.RAM SignatureArena NativeOrderedLookup NativeNumericFormation NativeSubstringPassInput NativeFragmentSplit
open RangeTree.RAM.Expr (reg)

def fields : List (ℕ×Expr) :=
  [(30,cell 62 0),(29,cell 62 0+6*cell 62 1),(33,cell 62 2),(32,cell 62 2+6*cell 62 3),
   (52,cell 62 4),(51,cell 62 5),(56,cell 62 6),(55,cell 62 7),
   (47,cell 63 0),(46,cell 63 1),(35,cell 63 5),(59,cell 63 1),(61,cell 63 5)]

def program := assigns fields
def changed : Finset ℕ := (fields.map Prod.fst).toFinset
def EndWords : EndRow → List ℕ
  | none => [0,0]
  | some (id,n) => [id+1,n]
def jobWords (g : Plan) := [g.leftBase,g.leftIds.length,g.rightBase,g.rightIds.length]++EndWords g.leftEnd++EndWords g.rightEnd

/-- Load the inputs to side preparation from the same serialized job used for
compression. The temporary journal cursor and cache plane pointers survive. -/
def Spec := (∀ (R inst hdr radix top root last : ℕ) (g : Plan) (w : ℕ→ℕ) (s : NatState),
  let h := [g.widthBase,g.sideBase,radix,top,root,g.dst,last]
  g.good R w → 128 ≤ inst → 128 ≤ hdr → inst+8<R → hdr+7<R →
  s.mem 62=inst → s.mem 63=hdr → wordsAt s.mem inst (jobWords g) → wordsAt s.mem hdr h →
  (∀x∈jobWords g,x<R) → (∀x∈h,x<R) →
  (∀b∈g.items,0<b.2) →
  Handles s.mem g.leftBase g.leftIds → Handles s.mem g.rightBase g.rightIds →
  (∀b∈g.items,s.mem (g.widthBase+b.1)=w b.1 ∧ s.mem (g.sideBase+b.1)≤1) →
  ∃ d : NatState,BEval R program s 13 d ∧ NativeSideRequestInput.Input g w d ∧ d.mem 59=g.sideBase ∧ d.mem 61=g.dst ∧
    d.input=s.input ∧ d.output=s.output ∧ ∀i,i∉changed → d.mem i=s.mem i) ∧ program.room
end DynApproxIdx.Main.NativePartitionArmArguments


