-- Prove2me | Definitions.hex_55.hex_3c.Def_DynApproxIdx_Main_NativeStringRepair
-- name    : DynApproxIdx_Main_NativeStringRepair
-- status  : Definition
-- author  : @pcharalampo
-- created : 2026-12-18T10:57:21.854485+00:00
-- url     : https://prove2.me/theorems/553ccc5a-cf66-53af-9c84-e335cc59c5b8
-- title:
--   Recover a native string payload from a directory repair walk
-- statement:
--   From actual directory splice contracts for successive passes, the semantic encoding of old and replacement entries, and an unchanged prefix between commits, reconstruct the full measured LCE column. A single native store copies the terminal code and completes the payload given the raw buffer. The result presupposes a repair trace and does not generate the edits.
-- source:
--   Derived native string infrastructure for Dynamic Approximate Text Indexing.

import Definitions.hex_bc.hex_a1.Def_DynApproxIdx_Main_NativeStringBoot
import Definitions.hex_dd.hex_f0.Def_DynApproxIdx_Main_DirectoryParseRepair
import Definitions.hex_10.hex_f2.Def_DynApproxIdx_Main_NativePublishTerminalParse

namespace DynApproxIdx.Main.StringDrivers.Repair
def Region (F q : ℕ) (m m' : ℕ → ℕ) := ∀ i, F ≤ i → i < q → m' i = m i

end DynApproxIdx.Main.StringDrivers.Repair

namespace DynApproxIdx.Main.StringDrivers.Repair
open SignatureArena NativeCompanionReplay NativeContextRead NativeParseInfo NativeLiteralSliceEqual
open OrderedNameTable (Entry)
open NativeMeasuredSplice (rawMass)

/-- Physical entry correctness, independent of the balancing and shape of the tree.
Entry coordinates contain the span product and the side bit for this pass. -/
structure ValidKey (R : ℕ) (op : FragmentPass) (name : ParseSymbol → ℕ)
    (inv : ℕ → ParseSymbol) (e : OrderedNameTable.Entry) : Prop where
  identified : name (inv e.2) = e.2
  bounded : e.2+1 < R
  raw : (MeasuredSpliceCompanion.decode e.1).1 * (MeasuredSpliceCompanion.decode e.1).2 =
    (inv e.2).spell.length
  side : (NativeOrderedLookup.parts e.1).1 - 1 = flag op (inv e.2)

def EncodedRow (R : ℕ) (op : FragmentPass) (name : ParseSymbol → ℕ)
    (inv : ℕ → ParseSymbol) (xs : List OrderedNameTable.Entry) :=
  ∀ e ∈ xs, ValidKey R op name inv e

def symbols (inv : ℕ → ParseSymbol) (xs : List OrderedNameTable.Entry) :=
  xs.map fun e => inv e.2

end DynApproxIdx.Main.StringDrivers.Repair

namespace DynApproxIdx.Main.StringDrivers.Repair
open MeasuredSequence OrderedNameTable NativeReplacementTree SignatureArena
open NativeMeasuredSplice (rawMass)

def patch (x : Table) (i n : ℕ) (width : ℕ → ℕ) (side : ℕ → Bool) (rs : List Row) :=
  splice orderOps x i n (build width side rs)

def cutPaste {α : Type} (xs ys : List α) (i n : ℕ) :=
  xs.take i ++ ys ++ xs.drop (i+n)

end DynApproxIdx.Main.StringDrivers.Repair

namespace DynApproxIdx.Main.StringDrivers.Repair
open NativeReplacementTree NativeParseInfo NumericParsePass
open MeasuredSpliceCompanion (decode)
open NativeOrderedLookup (parts)

/-- Semantic relationship to the table of interned ids. -/
def decodes (inv : ℕ → ParseSymbol) : Item → ParseSymbol
  | .keep i => inv i
  | .make (.letter x) => .letter x
  | .make (.power i n) => .power (inv i) n
  | .make (.pair i j) => .pair (inv i) (inv j)

def WidthOK (width : ℕ → ℕ) (inv : ℕ → ParseSymbol) : Item → Prop
  | .keep i | .make (.power i _) => width i = (inv i).spell.length
  | .make (.letter _) => True
  | .make (.pair i j) => width i = (inv i).spell.length ∧ width j = (inv j).spell.length

end DynApproxIdx.Main.StringDrivers.Repair

namespace DynApproxIdx.Main.StringDrivers.Repair
open SignatureArena NativeMeasuredSplice NativeReplacementTree
open NativeParseInfo (kind flag)
open NativeLiteralSliceEqual
open FixedScaleController (PassRow)
open RangeTree.RAM MeasuredSequence OrderedNameTable

/-- Only entries in the replacement buffer need new semantic evidence. -/
structure NewRows (op : FragmentPass) (name : ParseSymbol → ℕ) (inv : ℕ → ParseSymbol)
    (width : ℕ → ℕ) (side : ℕ → Bool) (rs : List Row) : Prop where
  identified : ∀ r ∈ rs, name (inv r.2)=r.2
  decoded : ∀ r ∈ rs, inv r.2=decodes inv r.1
  lengths : ∀ r ∈ rs, WidthOK width inv r.1
  bits : ∀ r ∈ rs, (if side r.2 then 1 else 0)=flag op (inv r.2)

end DynApproxIdx.Main.StringDrivers.Repair

namespace DynApproxIdx.Main.StringDrivers.Repair
open SignatureArena NativeMeasuredSplice NativeReplacementTree
open NativeParseInfo (kind)
open NativeContextRead (base)
open FixedScaleController (PassRow rowAt rowAddress header)
open RangeTree.RAM MeasuredSequence OrderedNameTable
open DirectoryParseRepair (minSource passCell)

def Plane (U C : ℕ) := C = U ∨ C = 34*U

def Clean (L top U : ℕ) (m m' : ℕ → ℕ) :=
  Region L top m m' ∧ ∀ C, Plane U C → Region (base C L) (base C top) m m'

end DynApproxIdx.Main.StringDrivers.Repair

namespace DynApproxIdx.Main.StringDrivers.Repair
open SignatureArena NativeMeasuredSplice NativeReplacementTree
open NativeParseInfo (kind)
open NativeLiteralSliceEqual (half)
open FixedScaleController (rowAt rowAddress PassRow)
open DirectoryParseRepair (minSource)
open RangeTree.RAM MeasuredSequence OrderedNameTable

/-- A change which preserves all rows of a repaired prefix. The unchanged
regions refer to addresses, not semantic row validity. -/
structure Prefix (D H U top last j : ℕ) (m m' : ℕ → ℕ) : Prop where
  grow : top ≤ last
  clean : Clean (minSource D H) top U m m'
  record : ∀ i, i < j → i < H → ∀ r, rowAt m D i r → rowAt m' D i r

/-- One pass of the directory edit. Beyond the platform's input and output
contracts, the obligations concern only original and replacement entries,
the expected splice, and scalar arena bounds. -/
inductive Step (D H R q U top last j : ℕ) (name : ParseSymbol → ℕ) (inv : ℕ → ParseSymbol)
    (op : FragmentPass) (xs : List ParseSymbol) (s t : NatState) : Prop where
  | edit {a : Arena} {row : PassRow} {x : Table} {old done : Finset ℕ}
      {width : ℕ → ℕ} {side : ℕ → Bool} {rs : List Row} {i n p w : ℕ}
      (pre : DirectoryParseRepair.Input (kind op) a j H D top U p row x i n width side rs old s)
      (radix : a.R=R) (jobs : a.jobs ≤ q) (mode : row.half=half op) (plane : Plane U a.C)
      (enc : EncodedRow a.R op name inv (flatten x))
      (fresh : NewRows op name inv width side rs)
      (eq : cutPaste (symbols inv (flatten x)) (rs.map fun r => inv r.2) i n = xs)
      (size : last=top+w) (cap : last ≤ U)
      (post : DirectoryParseRepair.Output (kind op) a j H D top w row (patch x i n width side rs) old done s t) :
      Step D H R q U top last j name inv op xs s t

end DynApproxIdx.Main.StringDrivers.Repair

namespace DynApproxIdx.Main.StringDrivers.Repair
open NativeLiteralSliceEqual
open FixedScaleController (rowAt rowAddress PassRow)
open DirectoryParseRepair (minSource)
open RangeTree.RAM

def finish : List FragmentPass → List ParseSymbol → List ParseSymbol
  | [],xs => xs
  | op::ops,xs => finish ops (op.apply xs)

/-- Computation between the actual directory commits can change scratch
and allocate more nodes, but must preserve the already committed prefix.
No invariant on the parse of the final state is assumed. -/
inductive Walk (D H R q U : ℕ) (name : ParseSymbol → ℕ) (inv : ℕ → ParseSymbol) :
    ℕ → ℕ → ℕ → List FragmentPass → List ParseSymbol → NatState → NatState → Prop where
  | done {j top last xs} {s t : NatState} (frame : Prefix D H U top last j s.mem t.mem) :
      Walk D H R q U name inv j top last [] xs s t
  | next {j top start mid last op ops xs} {s u v t : NatState}
      (setup : Prefix D H U top start j s.mem u.mem)
      (commit : Step D H R q U start mid j name inv op xs u v)
      (rest : Walk D H R q U name inv (j+1) mid last ops (op.apply xs) v t) :
      Walk D H R q U name inv j top last (op::ops) xs s t

end DynApproxIdx.Main.StringDrivers.Repair

namespace DynApproxIdx.Main.StringDrivers.Repair
open NativeLiteralSliceEqual (Names Terminal topTag)
open FixedScaleController (rowAt rowAddress PassRow header)
open DirectoryParseRepair (minSource loadWord)
open NativePublishTerminalParse (terminal codeOf)
open RangeTree.RAM

def tag (D H : ℕ) := D+5*H

/-- One fixed store to the first of 32 unused words separating rows from
the source arena. No register preparation and no new allocation. -/
def sealTag := Cmd.store (loadWord (header+4)+5*loadWord (header+5)) (loadWord terminal)

structure Header (D H : ℕ) (name : ParseSymbol → ℕ) (xs : List ParseSymbol) (s : NatState) : Prop where
  directory : s.mem (header+4)=D
  length : s.mem (header+5)=H
  code : s.mem terminal=codeOf (xs.map name)

end DynApproxIdx.Main.StringDrivers.Repair

namespace DynApproxIdx.Main.StringDrivers.Repair
open NativeLiteralSliceEqual (Names Terminal topTag)
open RangeTree.RAM

def descriptor (raw D H : ℕ) : Descriptor := ⟨raw,D,tag D H⟩

structure Buffer (F q B raw : ℕ) (a : List ℕ) (m : ℕ → ℕ) : Prop where
  size : a.length ≤ B
  start : F ≤ raw
  stop : raw + a.length < q
  data : ∀ i ≤ a.length, m (raw+i) = a[i]?.getD 0

end DynApproxIdx.Main.StringDrivers.Repair

namespace DynApproxIdx.Main.StringDrivers.Repair
open NativeLiteralSliceEqual (Names)
open RangeTree.RAM

/-- A walk is a trace of actual row contracts. It does not include a
directory, terminal witness or a ready string payload as a premise. -/
def RepairSpec : Prop :=
  sealTag.room ∧
  ∀ (F B D H R q U top last raw : ℕ) (s t : NatState)
    (name : ParseSymbol → ℕ) (inv : ℕ → ParseSymbol) (ops : List FragmentPass) (a : List ℕ),
    Walk D H R q U name inv 0 top last ops (a.map ParseSymbol.letter) s t →
    ops.length ≤ H ∧ top ≤ last ∧
    (160 ≤ D → tag D H < q → q ≤ R → F ≤ D →
      (finish ops (a.map ParseSymbol.letter)).length ≤ 1 →
      Names R name inv (finish ops (a.map ParseSymbol.letter)) →
      Header D H name (finish ops (a.map ParseSymbol.letter)) t →
      Buffer F q B raw a t.mem → (raw+a.length < tag D H ∨ tag D H < raw) →
      ∃ u, BEval R sealTag t 1 u ∧ Payload F R H q B ops name inv u.mem (descriptor raw D H) a ∧
        u.input=t.input ∧ u.output=t.output ∧ ∀ i, i ≠ tag D H → u.mem i=t.mem i)

end DynApproxIdx.Main.StringDrivers.Repair


