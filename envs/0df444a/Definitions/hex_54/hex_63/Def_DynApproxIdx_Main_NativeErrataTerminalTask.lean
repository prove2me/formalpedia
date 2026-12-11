-- Prove2me | Definitions.hex_54.hex_63.Def_DynApproxIdx_Main_NativeErrataTerminalTask
-- name    : DynApproxIdx_Main_NativeErrataTerminalTask
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:52:58.30949+00:00
-- url     : https://prove2.me/theorems/5463ae21-b0c4-5acb-80c0-bb726178319a
-- title:
--   Publish physical terminal tasks at the actual global cursor
-- statement:
--   The native terminal branches install a raw catalog or sort a private reference bank before publication while keeping the pending stack and global row base available.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_a7.hex_86.Def_DynApproxIdx_Main_NativeErrataTerminalDestination
import Definitions.hex_90.hex_3a.Def_DynApproxIdx_Main_NativeErrataPrivateSortInput
import Definitions.hex_e0.hex_cd.Def_DynApproxIdx_Main_NativeErrataSortedLeafTask

namespace DynApproxIdx.Main.NativeErrataTerminalTask
open RangeTree.RAM
open NativeNumericFormation (wordsAt)
open NativeErrataTaskStackIO (layout)
open NativePublishTerminalCatalog (Entry)
open NativeSortAndInstallTerminal (Parameters)
open NativeMergeCatalog (Model)
open NativeCatalogLookup (rowsAt)
open AnchorTerminalPostings (prefixLists)
open IndexedErrata (positions)
open NativeErrataTerminalDestination (select restore)

def raw := Cmd.seq select (.seq NativeErrataLeafTask.program restore)
def sorted (cmp : Cmd) := Cmd.seq NativeErrataPrivateSortInput.program
  (.seq select (.seq (NativeErrataSortedLeafTask.program cmp) restore))

structure CursorInput (R frame root row : ℕ) (prior : List ErrataBuckets.Entry) (s : NatState) : Prop where
  limits : 128 ≤ frame ∧ frame+106<R ∧ root+2*prior.length<R
  frameReg : s.mem 63=frame
  bases : s.mem (frame+105)=root ∧ s.mem (frame+24)=prior.length
  destination : row=root+2*prior.length

def Result (back : Bool) (frame stack top : ℕ) (a : Parameters) (prior : List ErrataBuckets.Entry)
    (xs : List Entry) (v : NatState) : Prop :=
  layout stack top frame v ∧ rowsAt a.destination (xs.map Entry.row) v.mem ∧
  prefixLists a.arena a.origin a.side a.domain v (fun i=>positions i 0 (prior++NativeBuildTerminalCatalog.abstractEntries back xs)) ∧
  v.mem (frame+24)=prior.length+xs.length

structure RawInput (back : Bool) (R frame stack top input root : ℕ) (a : Parameters)
    (prior : List ErrataBuckets.Entry) (xs : List Entry) (O : NatState→Prop) (s : NatState) : Prop where
  cursor : CursorInput R frame root a.destination prior s
  input : ∀ (u : NatState),u.mem (frame+29)=a.destination → u.mem 63=frame → (∀j,j≠frame+29 → u.mem j=s.mem j) →
    NativeErrataLeafTask.Input back R frame stack top input a prior xs u
  final : ∀ (u v : NatState),Result back frame stack top a prior xs u →
    v.mem (frame+29)=root → (∀j,j≠frame+29 → v.mem j=u.mem j) → O v
  baseKept : ∀ (u v : NatState),(∀j,128 ≤ j → j≠frame+24 → (j < frame+30 ∨ frame+32≤j) →
      NativePublishTerminalCatalog.untouched a.arena a.bank a.destination xs.length j →
      AnchorTerminalPostings.outside a.arena a.origin a.side a.domain j → v.mem j=u.mem j) →
    v.mem (frame+105)=u.mem (frame+105)

structure SortedInput (back : Bool) (σ frame stack top input src dst root : ℕ) (m : Model) (a : Parameters)
    (prior : List ErrataBuckets.Entry) (refs : List ℕ) (decode : ℕ→Entry) (O : NatState→Prop) (s : NatState) : Prop where
  copy : NativeErrataPrivateSortInput.Input (cap σ) frame m.g src dst input stack top refs s
  cursor : ∀ (u : NatState),layout stack top frame u → u.mem 51=src → u.mem 52=refs.length → wordsAt u.mem src refs →
    (∀j,128 ≤ j → NativeErrataLayerRootHeader.Apart frame m.g j → (j < src ∨ src+refs.length≤j) → u.mem j=s.mem j) →
    CursorInput (cap σ) frame root a.destination prior u
  input : ∀ (u v : NatState),layout stack top frame u → u.mem 51=src → u.mem 52=refs.length → wordsAt u.mem src refs →
    wordsAt u.mem (frame+32) [m.g,dst] → v.mem (frame+29)=a.destination →
    v.mem 63=frame → (∀j,j≠frame+29 → v.mem j=u.mem j) →
    NativeErrataSortedLeafTask.Input back σ frame stack top src dst m a prior refs decode v
  final : ∀ (u v : NatState) (out : List ℕ),Result back frame stack top a prior (out.map decode) u →
    NativeBuildTerminalCatalog.abstractEntries back (out.map decode) =
      (NativeBuildTerminalCatalog.abstractEntries back (refs.map decode)).mergeSort (fun x y=>x.2≤y.2) →
    v.mem (frame+29)=root → (∀j,j≠frame+29 → v.mem j=u.mem j) → O v
  baseKept : ∀ (u v : NatState),(∀j,128 ≤ j → j≠frame+24 → (j < frame+30 ∨ frame+32≤j) →
      (j < m.g+13 ∨ m.g+16≤j) → (j < m.g+18 ∨ m.g+25≤j) →
      NativeErrataSortedLeafTask.KeptBySort m src dst refs.length j →
      NativePublishTerminalCatalog.untouched a.arena a.bank a.destination refs.length j →
      AnchorTerminalPostings.outside a.arena a.origin a.side a.domain j → v.mem j=u.mem j) →
    v.mem (frame+105)=u.mem (frame+105)

def Spec : Prop :=
  (∀ (back : Bool) (R frame stack top input root : ℕ) (a : Parameters) (prior : List ErrataBuckets.Entry) (xs : List Entry)
    (O : NatState→Prop) (s : NatState),RawInput back R frame stack top input root a prior xs O s →
    ∃ d,BEval R raw s (14*xs.length+22) d ∧ layout stack top frame d ∧ O d ∧ d.input=s.input ∧ d.output=s.output) ∧
  (∀ (back : Bool) (σ frame stack top input src dst root : ℕ) (m : Model) (a : Parameters)
    (prior : List ErrataBuckets.Entry) (refs : List ℕ) (decode : ℕ→Entry) (O : NatState→Prop) (s : NatState),
    SortedInput back σ frame stack top input src dst root m a prior refs decode O s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 71+17*refs.length+NativeSortCatalog.Rate m refs.length*Nat.clog 2 (max 1 refs.length) ∧
      BEval (cap σ) (sorted m.compare) s cost d ∧ layout stack top frame d ∧ O d ∧ d.input=s.input ∧ d.output=s.output) ∧
  raw.room ∧ ∀cmp,cmp.room→(sorted cmp).room
end DynApproxIdx.Main.NativeErrataTerminalTask


