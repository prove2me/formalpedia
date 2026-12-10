-- Prove2me | Definitions.hex_d4.hex_33.Def_DynApproxIdx_Main_NativeRelayLoadedPatch
-- name    : DynApproxIdx_Main_NativeRelayLoadedPatch
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:25:41.081552+00:00
-- url     : https://prove2.me/theorems/d433a703-bfe7-52c2-8bd1-4f9cc12a63cc
-- title:
--   Relay a serialized patch through the width and side planes
-- statement:
--   The word RAM reads a published edit window and its permanent side plane, copies the canonical IDs into the three-word input format for the next level, and extends the spelling width table.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native fixed-scale parse patch controller.

import Definitions.hex_21.hex_0a.Def_DynApproxIdx_Main_NativePermanentSidePackets
import Definitions.hex_07.hex_bb.Def_DynApproxIdx_Main_NativePatchRelay

namespace DynApproxIdx.Main.NativeRelayLoadedPatch
open DynBrooks RangeTree.RAM FixedScaleController DirectoryParseRepair DualPatchFringes NativePatchWindowLoad
open OrderedNameTable NativeFragmentSplit NativeNumericFormation NativeNumericBatch NativeInternedParsePass NumericParsePass NativePatchRelay

def nextSide : ℕ := 158
def middleField : Window → ℕ | .old=>oldMiddle | .new=>newMiddle

def arguments (x : Window) : List (ℕ×Expr) :=
  [(61,loadWord (startField x)),(60,loadWord (startField x)+6*loadWord (startField x+1)),
   (58,loadWord (middleField x)),(47,68*loadWord (header+7)),(46,loadWord nextSide)]
def loadArgs (x : Window) := assigns (arguments x)
def program (x : Window) := Cmd.seq (loadArgs x) NativePatchRelay.program

def changed := ({61,60,58,47,46}:Finset ℕ) ∪ NativePatchRelay.regs

def Ready (R U src dst bits : ℕ) (which : Window) (w : ℕ→ℕ) (side : ℕ→Bool) (t : Table) (rs : List Item)
    (L L' symbols : List ParseSymbol) (s : NatState) :=
  let out:=pack t rs
  158 < R ∧ s.mem (startField which)=src ∧ s.mem (startField which+1)=rs.length ∧ s.mem (middleField which)=dst ∧
  s.mem (header+7)=U ∧ s.mem nextSide=bits ∧
  models t L ∧ L <+: L' ∧ models out.2 L' ∧ spells L' out.1 symbols ∧ spans w rs symbols ∧
  Layout R src dst (widths U) bits rs.length L'.length ∧ (∀x∈symbols,x.spell.length < R) ∧
  widthPlane (widths U) s.mem L ∧ (∀i∈out.1,s.mem (bits+i)=bit side i) ∧ wordsAt s.mem src (named w t rs)

def Spec := (∀ (R U src dst bits : ℕ) (which : Window) (w : ℕ→ℕ) (side : ℕ→Bool) (t : Table) (rs : List Item)
    (L L' symbols : List ParseSymbol) (s : NatState),
  Ready R U src dst bits which w side t rs L L' symbols s →
  ∃ d,BEval R (program which) s (10*rs.length+8) d ∧ d.input=s.input ∧ d.output=s.output ∧
    d.mem 57=dst+3*rs.length ∧ d.mem 58=dst ∧ d.mem 59=src+6*rs.length ∧
    wordsAt d.mem dst (source (spelling L') side (pack t rs).1) ∧ widthPlane (widths U) d.mem L' ∧
    (∀i,i∉changed → (i < dst ∨ dst+3*rs.length ≤ i) → (∀id∈(pack t rs).1,i≠widths U+id) → d.mem i=s.mem i)) ∧ ∀which,(program which).room
end DynApproxIdx.Main.NativeRelayLoadedPatch


