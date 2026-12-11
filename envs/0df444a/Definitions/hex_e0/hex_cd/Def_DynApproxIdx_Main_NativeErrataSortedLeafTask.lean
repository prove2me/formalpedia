-- Prove2me | Definitions.hex_e0.hex_cd.Def_DynApproxIdx_Main_NativeErrataSortedLeafTask
-- name    : DynApproxIdx_Main_NativeErrataSortedLeafTask
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:41:13.340406+00:00
-- url     : https://prove2.me/theorems/e0cde5b6-a90c-51f9-9a88-b4ab1019568d
-- title:
--   Install a complete physical sorted terminal task and restore the pending stack
-- statement:
--   Uses the task’s actual reference array to initialize the native stable sorting and publication stages, then returns the stack controls.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_33.hex_ec.Def_DynApproxIdx_Main_NativeErrataSortTaskHeader

namespace DynApproxIdx.Main.NativeErrataSortedLeafTask
open RangeTree.RAM NativeNumericFormation NativeMergeCatalog NativeCatalogSortPass
open NativeSortAndInstallTerminal (Parameters Decoded Table Kept)
open NativePublishTerminalCatalog (Entry)
open NativeErrataLeafTask (saved header)
open NativeErrataTaskStackIO (layout)

def program (cmp : Cmd) := Cmd.seq (NativeErrataCallFrame.save 30 saved)
  (.seq NativeErrataSortTaskHeader.program (.seq (NativeStableTerminalOffset.program cmp) (NativeErrataCallFrame.restore 30 saved)))

def KeptBySort (m : Model) (src dst n j : ℕ) :=
  m.held j ∧ ¬NativeCatalogSortPass.control m j ∧ outside src n j ∧ outside dst n j

def AtSort (g src dst frame n : ℕ) (a : Parameters) (u : NatState) : Prop :=
  u.mem 63=frame ∧ u.mem 6=g ∧ wordsAt u.mem (g+13) [src,dst,n] ∧
  wordsAt u.mem (g+18) (a.header n++[frame])

structure Input (back : Bool) (σ frame stack top src dst : ℕ) (m : Model) (a : Parameters)
    (prior : List ErrataBuckets.Entry) (xs : List ℕ) (decode : ℕ→Entry) (s : NatState) : Prop where
  wordSize : m.R=cap σ
  fit : Fit m src dst xs.length
  room : 2*(xs.length+1) < m.R ∧ m.g+25 < m.R ∧ 128 ≤ frame ∧ frame+34 < m.R
  destinationLow : 128 ≤ a.destination
  scratchApart : frame+32 ≤ m.g+13 ∨ m.g+25 ≤ frame+30
  stackFit : stack < m.R ∧ top < m.R
  source : s.mem 51=src ∧ s.mem 52=xs.length
  stack : layout stack top frame s
  args : wordsAt s.mem (frame+25) (header a)
  arenas : wordsAt s.mem (frame+32) [m.g,dst]
  fieldsFit : ∀ v∈header a,v < m.R
  terminalFit : ∀v∈a.header xs.length,v < m.R
  stable : Stable m
  oracle : Oracle m
  writable : ∀ v∈NativeSortAndInstallTerminal.fields,m.writable v.1
  preserved : Kept m src dst xs.length
  pointerPreserved : KeptBySort m src dst xs.length (m.g+24)
  pFit : ∀p∈xs,p < m.R
  key : ∀p∈xs,(decode p).key.descriptor=p ∧ (decode p).key.text back=m.key p
  keptStack : ∀ j∈([frame+30,frame+31] : List ℕ),KeptBySort m src dst xs.length j ∧
    NativePublishTerminalCatalog.untouched a.arena a.bank a.destination xs.length j ∧
    AnchorTerminalPostings.outside a.arena a.origin a.side a.domain j
  ready : ∀u,AtSort m.g src dst frame xs.length a u →
    (∀j,128 ≤ j → (j < frame+30 ∨ frame+32 ≤ j) → (j < m.g+13 ∨ m.g+16 ≤ j) →
      (j < m.g+18 ∨ m.g+25 ≤ j) → u.mem j=s.mem j) → m.valid u ∧ wordsAt u.mem src xs
  install : ∀ base out u,out.Perm xs → (base=src ∨ base=dst) → u.mem 63=frame →
    Decoded a base xs.length u → wordsAt u.mem base out →
    NativePublishErrataCatalogOffset.Input back (cap σ) frame a.arena a.bank a.origin a.side a.domain base a.destination prior (out.map decode) u

def Spec : Prop :=
  (∀ (back : Bool) (σ frame stack top src dst : ℕ) (m : Model) (a : Parameters)
    (prior : List ErrataBuckets.Entry) (xs : List ℕ) (decode : ℕ→Entry) (s : NatState),
    Input back σ frame stack top src dst m a prior xs decode s →
    ∃ (cost : ℕ) (d : NatState) (out : List ℕ),
      cost ≤ 43+14*xs.length+NativeSortCatalog.Rate m xs.length*Nat.clog 2 (max 1 xs.length) ∧
      BEval (cap σ) (program m.compare) s cost d ∧ layout stack top frame d ∧
      out=xs.mergeSort (fun a b=>decide (m.key a ≤ m.key b)) ∧
      NativeBuildTerminalCatalog.abstractEntries back (out.map decode) =
        (NativeBuildTerminalCatalog.abstractEntries back (xs.map decode)).mergeSort (fun x y=>x.2≤y.2) ∧
      NativeCatalogLookup.rowsAt a.destination ((out.map decode).map Entry.row) d.mem ∧
      AnchorTerminalPostings.prefixLists a.arena a.origin a.side a.domain d (fun i=>IndexedErrata.positions i 0 (prior++NativeBuildTerminalCatalog.abstractEntries back (out.map decode))) ∧
      d.mem (frame+24)=prior.length+xs.length ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,128 ≤ j → j≠frame+24 → (j < frame+30 ∨ frame+32 ≤ j) →
        (j < m.g+13 ∨ m.g+16 ≤ j) → (j < m.g+18 ∨ m.g+25 ≤ j) → KeptBySort m src dst xs.length j →
        NativePublishTerminalCatalog.untouched a.arena a.bank a.destination xs.length j →
        AnchorTerminalPostings.outside a.arena a.origin a.side a.domain j → d.mem j=s.mem j) ∧
  ∀cmp,cmp.room → (program cmp).room
end DynApproxIdx.Main.NativeErrataSortedLeafTask


