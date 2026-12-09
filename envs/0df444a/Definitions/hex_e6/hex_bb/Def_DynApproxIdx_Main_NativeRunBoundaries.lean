-- Prove2me | Definitions.hex_e6.hex_bb.Def_DynApproxIdx_Main_NativeRunBoundaries
-- name    : DynApproxIdx_Main_NativeRunBoundaries
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T20:14:55.380351+00:00
-- url     : https://prove2.me/theorems/e6bbf255-a67d-5134-941b-67c4d55cb56b
-- title:
--   Constant-time compressed run endpoint repair on a compact parse record array
-- statement:
--   The compressed parser may represent each external positive run by one token. Adding its remaining arity to the first or last run descriptor and the corresponding amount to the stored raw width produces exactly the run decomposition of the fully expanded word. The fixed native repair takes at most seven bounded instructions regardless of either external arity. It handles missing endpoints, empty fragments, and a single descriptor affected from both ends.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, local patch emission without materializing long boundary runs.

import Definitions.hex_c6.hex_c9.Def_DynApproxIdx_Main_NativeInternedParsePass

namespace DynApproxIdx.Main.NativeRunBoundaries
open NativeNumericFormation NumericParsePass RangeTree.RAM SignatureArena
open RangeTree.RAM.Expr (reg)

abbrev Row := ℕ×ℕ
/-- The count field of an optional boundary is its positive arity minus one. -/
abbrev Edge := Option Row
def extra (a : Edge) := (a.map Prod.snd).getD 0
def one (a : Edge) := a.toList.map Prod.fst
def full (a : Edge) := a.toList.flatMap fun r => List.replicate (r.2+1) r.1
def narrow (a b : Edge) (xs : List ℕ) := one a++xs++one b
def expanded (a b : Edge) (xs : List ℕ) := full a++xs++full b
def inc (k : ℕ) (r : Row) : Row := (r.1,r.2+k)
def front (k : ℕ) : List Row → List Row | [] => [] | r::rs => inc k r::rs
def back (k : ℕ) : List Row → List Row | [] => [] | [r] => [inc k r] | r::b::rs => r::back k (b::rs)
def payload (rs : List Row) := rs.map (fun r => Item.make (.power r.1 r.2))
def mass (width : ℕ→ℕ) (rs : List Row) := (rs.map fun r => r.2*width r.1).sum
def population (rs : List Row) := (rs.map Prod.snd).sum
def bumpAt (ptr delta : ℕ) := Cmd.seq (.store (pointer ptr 2) (cell ptr 2+reg delta))
  (.store (pointer ptr 4) (cell ptr 4+reg delta*cell ptr 3))
def fixFirst := Cmd.ifLt 0 (reg 62) (bumpAt 59 62) .skip
def fixLast := Cmd.ifLt 0 (reg 63) (.seq (.set 57 (reg 60-6)) (bumpAt 57 63)) .skip
def fix := Cmd.seq fixFirst fixLast

/-- Two bounded record updates restore the full arities without reading either
external run token by token. The first and last descriptors may be the same. -/
def NativeRunRepairSpec : Prop :=
  (∀ (R q k j : ℕ) (w : ℕ→ℕ) (rs : List Row) (s : NatState),
    128 ≤ q → q+6*rs.length<R → k<R → j<R → (rs=[] → k=0 ∧ j=0) →
    (∀ a∈rs,w a.1<R) → population (back j (front k rs))<R → mass w (back j (front k rs))<R →
    s.mem 59=q → s.mem 60=q+6*rs.length → s.mem 62=k → s.mem 63=j →
    wordsAt s.mem q (records w (payload rs)) →
    ∃ (cost : ℕ) (d : NatState),cost≤7 ∧ BEval R fix s cost d ∧ d.input=s.input ∧ d.output=s.output ∧
      wordsAt d.mem q (records w (payload (back j (front k rs)))) ∧
      ∀ i,i≠57 → (i<q ∨ q+6*rs.length ≤ i) → d.mem i=s.mem i) ∧ fix.room

end DynApproxIdx.Main.NativeRunBoundaries


