-- Prove2me | Definitions.hex_d0.hex_7f.Def_DynApproxIdx_Main_NativeErrataDepthSuffixPass
-- name    : DynApproxIdx_Main_NativeErrataDepthSuffixPass
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:50:51.95397+00:00
-- url     : https://prove2.me/theorems/d07fb3a5-93d5-5293-9496-298e3f878cf8
-- title:
--   Publish the suffix catalog and symbol descendants of every depth bucket
-- statement:
--   The native loop saves each actual depth-bucket cursor around the suffix builder and advances through all of the original weighted buckets.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_fb.hex_59.Def_DynApproxIdx_Main_NativeErrataProcessDepthSuffix
import Definitions.hex_cc.hex_a4.Def_DynApproxIdx_Main_NativeErrataDepthPassSetup

namespace DynApproxIdx.Main.NativeErrataDepthSuffixPass
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (wordsAt)
open NativeErrataAllocateDepthSuffix (Layout Image)
open NativeErrataProcessDepthSuffix (Stages)
open NativeErrataBucketPassStep (Cursor)
open NativeLexCatalogOrder (Key)
open NativePublishTerminalCatalog (Entry)
open NativeErrataPayloadInvoke (Header)
open NativeSortAndInstallTerminal (Parameters)
open GroupRouting (Piece)
open WeightedGroups (Item)

def registers : List ℕ := [40,41,42,43,44]
def parked (table i original bank total : ℕ) := [table,i,original,bank,total]
def iteration (back edit : Bool) (x : Layout) (stage : Stages) :=
  Cmd.seq (NativeErrataCallFrame.save 54 registers)
    (.seq (NativeErrataProcessDepthSuffix.program back edit x stage)
      (.seq (NativeErrataCallFrame.restore 54 registers) (incr 41)))
def program (back edit : Bool) (x : Layout) (stage : Stages) :=
  Cmd.whileLt (reg 41) (reg 44) (iteration back edit x stage)

def current (x : Layout) (i cursor : ℕ) := {x with index:=i,start:=cursor}

structure Body (back edit : Bool) (x : Layout) (stage : Stages) (bs : List Item) (ids : List ℕ) (i cost : ℕ)
    (inv : ℕ→NatState→Prop) (s : NatState) : Prop where
  plan : ∃ (cursor : ℕ) (h : Header) (majority : Key) (db : List Entry) (a : Parameters) (prior : List ErrataBuckets.Entry)
    (V A : NatState→Prop) (B C D : List Piece→NatState→Prop),
    NativeErrataProcessDepthSuffix.Input back edit (current x i cursor) stage bs ids h majority db a prior V s A B C D ∧
    (∀u (im : Image back (current x i cursor) h majority bs[i]!.1 db u),
      NativeErrataAllocateDepthSuffix.work back (current x i cursor) h majority bs[i]!.1 db+14*db.length+17+
        NativeErrataSymbolHandlePass.work x.g db.length h.stride im.symbols im.trace ≤ cost) ∧
    (∀ (u d : NatState) (im : Image back (current x i cursor) h majority bs[i]!.1 db u),
      D (NativeErrataSymbolHandlePass.pieces x.g db.length im.symbols) d →
      d.mem 63=x.frame ∧ wordsAt d.mem (x.frame+54) (parked x.table i x.original x.bank bs.length) ∧ inv (i+1) d)

structure Input (back edit : Bool) (x : Layout) (stage : Stages) (bs : List Item) (ids costs : List ℕ)
    (V : ℕ→NatState→Prop) (s : NatState) : Prop where
  bounds : 128 ≤ x.frame ∧ x.frame+59<cap x.σ ∧ x.table<cap x.σ ∧ x.original<cap x.σ ∧ x.bank<cap x.σ ∧ bs.length<cap x.σ
  count : costs.length=bs.length
  cursor : Cursor x.frame x.table 0 x.original x.bank bs.length s
  initial : V 0 s
  stable : ∀ i u v,V i u → v.mem 63=x.frame → (∀j,128 ≤ j → v.mem j=u.mem j) → V i v
  body : ∀i,i<bs.length → ∀ u v,Cursor x.frame x.table i x.original x.bank bs.length u → V i u →
    v.mem 63=x.frame → wordsAt v.mem (x.frame+54) (parked x.table i x.original x.bank bs.length) →
    (∀j,j<x.frame+54 ∨ x.frame+59≤j → v.mem j=u.mem j) →
    Body back edit x stage bs ids i costs[i]! V v

def Spec : Prop :=
  (∀ (back edit : Bool) (x : Layout) (stage : Stages) (bs : List Item) (ids costs : List ℕ)
    (V : ℕ→NatState→Prop) (s : NatState),Input back edit x stage bs ids costs V s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ costs.sum+12*bs.length+1 ∧ BEval (cap x.σ) (program back edit x stage) s cost d ∧
      Cursor x.frame x.table bs.length x.original x.bank bs.length d ∧ V bs.length d ∧ d.input=s.input ∧ d.output=s.output) ∧
  ∀back edit x stage,(program back edit x stage).room
end DynApproxIdx.Main.NativeErrataDepthSuffixPass


