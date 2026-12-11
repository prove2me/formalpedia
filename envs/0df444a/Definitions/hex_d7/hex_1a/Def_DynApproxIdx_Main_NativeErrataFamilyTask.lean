-- Prove2me | Definitions.hex_d7.hex_1a.Def_DynApproxIdx_Main_NativeErrataFamilyTask
-- name    : DynApproxIdx_Main_NativeErrataFamilyTask
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:55:59.463804+00:00
-- url     : https://prove2.me/theorems/d71a4311-205f-5145-86bf-9c6b9e0c8e4b
-- title:
--   Execute a physical internal errata-catalog task
-- statement:
--   The concrete task body installs the original and derived direct catalogs and pushes exactly the successors of the pruned recursive family.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_52.hex_38.Def_DynApproxIdx_Main_NativeErrataPreparedFamilyRoot
import Definitions.hex_7b.hex_58.Def_DynApproxIdx_Main_NativeErrataDepthHandlePass
import Definitions.hex_d0.hex_7f.Def_DynApproxIdx_Main_NativeErrataDepthSuffixPass
import Definitions.hex_27.hex_01.Def_DynApproxIdx_Main_NativeErrataCloseFamily

namespace DynApproxIdx.Main.NativeErrataFamilyTask
open RangeTree.RAM
open NativeNumericFormation (wordsAt)
open NativeLexCatalogOrder (Key)
open NativePublishTerminalCatalog (Entry)
open NativeErrataPayloadInvoke (Header)
open NativeErrataTaskStackIO (layout)
open NativeErrataResidentTaskStack (Resident Stored)
open NativeErrataPreparedFamilyRoot (Image)
open NativeErrataChildQueues (Queue finalOrder)
open NativeSortAndInstallTerminal (Parameters)
open NativeErrataBucketPassStep (Cursor)
open NativeErrataRoutingBuild (Job data)
open NativePackedSymbolRouting (arenaEnd buckets projection queue nodes)
open NativeErrataCatalogVisit (layout)
open NativeErrataPruneCatalogTasks (prune)
open NativeMergeCatalog (Model)
open GroupRouting (Piece)

structure Plan where
  root : NativeErrataPreparedFamilyRoot.Layout
  suffix : NativeErrataAllocateDepthSuffix.Layout
  preorder : ℕ

def sameStage := NativeErrataFamilyQueueSetup.same.2
def lowerStage := 70
def rawSymbolStage := 76
def rawDepthStage := 82
def correctedStage := 88
def rawHold := 60
def stages (p : Plan) : NativeErrataProcessDepthSuffix.Stages := ⟨p.preorder,rawSymbolStage,lowerStage,sameStage⟩
def suffixFor (p : Plan) (n bank : ℕ) :=
  {p.suffix with σ:=p.root.σ,frame:=p.root.frame,table:=buckets p.root.g n,original:=projection p.root.g n,bank:=bank}

def program (back edit : Bool) (p : Plan) (cmp : Cmd) :=
  Cmd.seq NativeErrataFamilyQueueSetup.program
    (.seq NativeErrataLayerRootHeader.program
      (.seq (NativeErrataPreparedFamilyRoot.program back p.root cmp)
        (.seq NativeErrataPublishSuffix.program
          (.seq (NativeErrataDepthHandlePass.program rawHold rawDepthStage correctedStage)
            (.seq NativeErrataDepthPassSetup.program
              (.seq (NativeErrataDepthSuffixPass.program back edit p.suffix (stages p)) NativeErrataCloseFamily.program))))))

def OriginalPosted (back : Bool) (frame : ℕ) (a : Parameters) (prior : List ErrataBuckets.Entry) (xs : List Entry) (v : NatState) :=
  NativeErrataProcessDepthSuffix.Posted back frame a prior xs v


structure Input (back edit : Bool) (p : Plan) (lex : Model) (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol)
    (xs : List Entry) (decode : ℕ→Key) (h : Header) (dbs : ∀ {u},Image back p.root (xs.map Entry.key) u→List (List Entry))
    (V : ∀u,Image back p.root (xs.map Entry.key) u→NatState→Prop)
    (A B : List Piece→NatState→Prop) (C : ℕ→NatState→Prop)
    (a : Parameters) (prior : List ErrataBuckets.Entry) (base budget lowerReach reach : ℕ) (pending : List Resident)
    (queueAt : ℕ→ℕ) (costs : List ℕ) (O : List (List ErrataBuckets.Entry)→NatState→Prop) (s : NatState) : Prop where
  room : 128 ≤ p.root.frame ∧ p.root.frame+104<cap p.root.σ ∧ p.root.frame+99≤p.root.g ∧ p.root.g+32<cap p.root.σ
  live : budget<cap p.root.σ ∧ lowerReach<cap p.root.σ ∧ reach+1<cap p.root.σ
  source : s.mem 51=p.root.table ∧ s.mem 52=xs.length
  stack : NativeErrataTaskStackIO.layout base pending.length p.root.frame s
  args : ∀j∈[p.root.src,p.root.dst,p.root.table,xs.length,base,pending.length],j<cap p.root.σ
  rootAt : wordsAt s.mem (p.root.frame+96) [p.root.g,p.root.src,p.root.dst]
  controls : NativeErrataFamilyQueueSetup.Ready p.root.frame budget lowerReach reach s
  queueWords : ∀q∈NativeErrataFamilyQueueSetup.all,queueAt q.1<cap p.root.σ ∧ s.mem (p.root.frame+q.1)=queueAt q.1
  root : ∀t u,NativeErrataFamilyQueueSetup.Stored p.root.frame budget lowerReach reach queueAt t →
    (∀j,j∉NativeErrataFamilyQueueSetup.scratch → NativeErrataFamilyQueueSetup.outside p.root.frame j → t.mem j=s.mem j) →
    NativeErrataLayerRootHeader.Controls p.root.frame p.root.g p.root.src p.root.dst p.root.table xs.length base pending.length u →
    (∀j,128 ≤ j → NativeErrataLayerRootHeader.Apart p.root.frame p.root.g j → u.mem j=t.mem j) →
    NativeErrataPreparedFamilyRoot.Input back edit p.root lex name inv (xs.map Entry.key) decode h (@dbs) V u
  original : ∀u (im : Image back p.root (xs.map Entry.key) u) v,V u im v →
    NativeErrataPublishSuffix.Input back (cap p.root.σ) p.root.frame p.root.table a prior xs v
  depth : ∀u (im : Image back p.root (xs.map Entry.key) u) v w,V u im v →
    OriginalPosted back p.root.frame a prior xs w →
    (∀j,128 ≤ j → NativeErrataPublishRawHandle.Updating p.root.frame a prior xs.length j → w.mem j=v.mem j) →
    NativeErrataDepthHandlePass.Input (cap p.root.σ) p.root.frame p.root.g xs.length im.tableBank p.preorder
      rawHold rawDepthStage correctedStage im.bucketsOf im.order im.trace A B w
  beforeSuffix : ∀u (im : Image back p.root (xs.map Entry.key) u) v,
    B ((NativeErrataRoutedWalkStart.ordered p.root.g xs.length im.bucketsOf).flatMap NativeErrataCatalogHandles.handlesOf) v →
    v.mem 63=p.root.frame ∧ v.mem (p.root.frame+32)=p.root.g ∧ v.mem (p.root.frame+34)=xs.length ∧
    v.mem (p.root.g+13)=im.tableBank ∧ arenaEnd p.root.g xs.length<cap p.root.σ ∧ im.tableBank<cap p.root.σ ∧
    im.bucketsOf.length<cap p.root.σ ∧ wordsAt v.mem (queue p.root.g xs.length) (data im.trace)
  suffixStep : ∀u (im : Image back p.root (xs.map Entry.key) u) v w,
    B ((NativeErrataRoutedWalkStart.ordered p.root.g xs.length im.bucketsOf).flatMap NativeErrataCatalogHandles.handlesOf) v →
    Cursor p.root.frame (buckets p.root.g xs.length) 0 (projection p.root.g xs.length) im.tableBank im.bucketsOf.length w →
    (∀j,128 ≤ j → w.mem j=v.mem j) →
    NativeErrataDepthSuffixPass.Input back edit (suffixFor p xs.length im.tableBank) (stages p) im.bucketsOf im.order costs C w
  close : ∀u (im : Image back p.root (xs.map Entry.key) u) v,C im.bucketsOf.length v →
    ∃ qs,NativeErrataCloseFamily.Input edit (cap p.root.σ) p.root.frame base budget lowerReach reach
      (NativeBuildTerminalCatalog.abstractEntries back xs) qs pending v ∧
      ∀d,d.mem 63=p.root.frame →
        (∀j,128 ≤ j → (j < NativeErrataTaskStackIO.slot base pending.length ∨
          NativeErrataTaskStackIO.slot base (NativeErrataChildQueues.total qs+pending.length) ≤ j) → d.mem j=v.mem j) →
        O (prune edit (.layer budget lowerReach (reach+1) (NativeBuildTerminalCatalog.abstractEntries back xs))).1 d

def Spec : Prop :=
  (∀ (back edit : Bool) (p : Plan) (lex : Model) (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol)
    (xs : List Entry) (decode : ℕ→Key) (h : Header) (dbs : ∀ {u},Image back p.root (xs.map Entry.key) u→List (List Entry))
    (V : ∀u,Image back p.root (xs.map Entry.key) u→NatState→Prop)
    (A B : List Piece→NatState→Prop) (C : ℕ→NatState→Prop)
    (a : Parameters) (prior : List ErrataBuckets.Entry) (base budget lowerReach reach : ℕ) (pending : List Resident)
    (queueAt : ℕ→ℕ) (costs : List ℕ) (O : List (List ErrataBuckets.Entry)→NatState→Prop) (s : NatState),
    Input back edit p lex name inv xs decode h (@dbs) V A B C a prior base budget lowerReach reach pending queueAt costs O s →
    ∃ (cost : ℕ) (u d : NatState) (im : Image back p.root (xs.map Entry.key) u) (qs : List Queue),
      let children:=finalOrder qs []
      cost ≤ 87+14*xs.length+NativeErrataPreparedFamilyRoot.rootWork back p.root lex (xs.map Entry.key)+
        (18*im.key.slices.length+32+((dbs im).map (NativeErrataBucketPass.budget h)).sum)+
        NativeErrataDepthHandlePass.work p.root.g xs.length im.bucketsOf im.trace+
        costs.sum+12*im.bucketsOf.length+NativeErrataCloseFamily.work qs ∧
      BEval (cap p.root.σ) (program back edit p lex.compare) s cost d ∧
      NativeErrataTaskStackIO.layout base (children++pending).length p.root.frame d ∧ Stored base d (children++pending) ∧
      children.map Resident.task=(prune edit (.layer budget lowerReach (reach+1) (NativeBuildTerminalCatalog.abstractEntries back xs))).2 ∧
      O (prune edit (.layer budget lowerReach (reach+1) (NativeBuildTerminalCatalog.abstractEntries back xs))).1 d ∧
      d.input=s.input ∧ d.output=s.output) ∧
  ∀back edit p cmp,cmp.room→(program back edit p cmp).room
end DynApproxIdx.Main.NativeErrataFamilyTask


