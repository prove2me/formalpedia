-- Prove2me | Definitions.hex_c7.hex_98.Def_DynApproxIdx_Main_NativeReplacementTree
-- name    : DynApproxIdx_Main_NativeReplacementTree
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T21:14:44.396887+00:00
-- url     : https://prove2.me/theorems/c798b088-4cda-5a2e-9267-e61796470f4b
-- title:
--   Persistent construction of an edit replacement tree from compact emitted parse records
-- statement:
--   The word RAM converts the consecutive six-word records emitted by a local parsing pass into a balanced, persistent replacement tree. Its leaves contain the previously interned token IDs, a bit for the next half-pass, and the factors of the raw width. Power records retain their multiplicities. With m output tokens the routine uses O(m log²(m+2)) instructions and allocated words. Every address reachable from the resulting tree is newly allocated, and its relabelling is exactly the symbolic replacement used in the parse-level edit.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, local updates to the dynamic recompression hierarchy.

import Definitions.hex_60.hex_5c.Def_DynApproxIdx_Main_MeasuredSequenceRelabelling
import Definitions.hex_61.hex_55.Def_DynApproxIdx_Main_LocalParseSplice
import Definitions.hex_1c.hex_a4.Def_DynApproxIdx_Main_NativeNumericBatch
import Definitions.hex_89.hex_dd.Def_DynApproxIdx_Main_NativeSpliceProvenance

namespace DynApproxIdx.Main.NativeReplacementTree
open MeasuredSequence OrderedNameTable NativeOrderedLookup SignatureArena NumericParsePass NativeNumericFormation NativeNumericBatch RangeTree.RAM
open RangeTree.RAM.Expr (reg)
abbrev Row := Item×ℕ

def arity (r : Row) := match r.1 with | .make (.power _ n)=>n | _=>1
def unitWidth (w : ℕ→ℕ) (r : Row) := match r.1 with
  | .keep x | .make (.power x _)=>w x | .make (.pair x y)=>w x+w y | .make (.letter _)=>1
def entry (w : ℕ→ℕ) (side : ℕ→Bool) (r : Row) : Entry :=
  (if side r.2 then .pair (arity r) (unitWidth w r) else .power (arity r) (unitWidth w r),r.2)
def prepend (e : Entry) (t : Table) := splice orderOps t 0 0 (some (tip orderOps e))
def build (w : ℕ→ℕ) (side : ℕ→Bool) (rs : List Row) := rs.foldr (fun r t=>prepend (entry w side r) t) none
def rowWords (w : ℕ→ℕ) (r : Row) := filled w r.1 r.2
def buffer (w : ℕ→ℕ) (rs : List Row) := rs.flatMap (rowWords w)
def namedRows (t : Table) : List Item→List Row
  | []=>[] | x::xs=>let p:=NumericParsePass.put t x;(x,p.1)::namedRows p.2 xs
def readyAt (R B bitBase : ℕ) (w : ℕ→ℕ) (side : ℕ→Bool) (r : Row) :=
  below B (entry w side r).1 ∧ r.2+1<R ∧ bitBase+r.2<R
def bitPlane (bitBase : ℕ) (side : ℕ→Bool) (m : ℕ→ℕ) (rs : List Row) :=
  ∀r∈rs,m (bitBase+r.2)=if side r.2 then 1 else 0
def fresh (lo : ℕ) (s : NatState) (r : ℕ) (t : Table) := ∀j,j∈SignatureProvenance.optional s r t → lo ≤ j

def loadNormal := Cmd.seq (.set 8 1) (.set 9 (cell 57 4))
def loadPower := Cmd.seq (.set 8 (cell 57 2)) (.set 9 (cell 57 3))
def loadShape := Cmd.ifLt (cell 57 0) 1 loadNormal (.ifLt (cell 57 0) 2 loadPower loadNormal)
def loadToken := Cmd.seq (.set 10 (cell 57 5)) (.seq (.set 7 (.load (reg 46+reg 10)+1)) loadShape)
def addToken := Cmd.seq loadToken (.seq leafCmd (.seq (.set 51 (reg 6)) (.seq (.set 6 (reg 6+13))
  (.seq (.set 52 0) (.seq (.set 53 0) (.seq nativeSplice (.set 50 (reg 54))))))))
def loop := Cmd.whileLt (reg 58) (reg 57) (.seq (.set 57 (reg 57-6)) addToken)
def program := Cmd.seq (.set 50 0) loop
def regs := insert 57 (insert 50 (insert 53 (insert 52 (insert 51 (insert 10 (insert 9 (insert 8 (insert 7 spliceRegisters))))))))
def wordsPerRow (N : ℕ) := 1120*(logBound N)^2
def ticksPerRow (N : ℕ) := 1800*(logBound N)^2

def NativeReplacementTreeSpec : Prop :=
  (∀ (R B top q bitBase : ℕ) (w : ℕ→ℕ) (side : ℕ→Bool) (rs : List Row) (s : NatState),
    let N:=rs.length
    128 ≤ top → B<R → top+wordsPerRow N*N ≤ q → top+wordsPerRow N*N ≤ bitBase → q+6*N<R → bitBase<R → N+2<R →
    (∀r∈rs,readyAt R B bitBase w side r) → bitPlane bitBase side s.mem rs → wordsAt s.mem q (buffer w rs) →
    s.mem 6=top → s.mem 46=bitBase → s.mem 57=q+6*N → s.mem 58=q →
    ∃ (cost words : ℕ) (d : NatState),cost ≤ ticksPerRow N*N+2 ∧ words ≤ wordsPerRow N*N ∧ BEval R program s cost d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+words ∧ d.mem 57=q ∧ optionPlaced B R (top+words) d 50 (build w side rs) ∧
      Sound orderOps (build w side rs) ∧ flatten (build w side rs)=rs.map (entry w side) ∧ fresh top d 50 (build w side rs) ∧
      ∀j,j∉regs → (j<top ∨ top+words ≤ j) → d.mem j=s.mem j) ∧ program.room ∧
    ∀ (w : ℕ→ℕ) (t : Table) (xs : List Item),buffer w (namedRows t xs)=named w t xs

/-- The balanced tree also has the exact shape of the symbolic replacement used
by the local recompression edit recurrence after its IDs have been decoded. -/
def ReplacementSpellingSpec : Prop :=
  ∀ (op : FragmentPass) (w : ℕ→ℕ) (side : ℕ→Bool) (decode : ℕ→ParseSymbol) (rs : List Row),
    MeasuredSequenceRelabelling.seq (MeasuredParseEndpoints.ops op) (fun e : Entry=>decode e.2) (build w side rs)=
      LocalParseSplice.fromList op (rs.map (fun r=>decode r.2))

end DynApproxIdx.Main.NativeReplacementTree


