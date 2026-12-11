-- Prove2me | Definitions.hex_33.hex_7e.Def_DynApproxIdx_Main_NativeErrataRootFromReferences
-- name    : DynApproxIdx_Main_NativeErrataRootFromReferences
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:41:03.598359+00:00
-- url     : https://prove2.me/theorems/337ea5a5-d42a-54cc-9e06-326e9402be03
-- title:
--   Build the exact native errata root from physical entry references
-- statement:
--   Copies and sorts actual references, finds the retained majority key, and builds the stable original-order routing and its task log.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_ec.hex_ab.Def_DynApproxIdx_Main_NativeOriginalOrderErrataRoot
import Definitions.hex_54.hex_02.Def_DynApproxIdx_Main_NativeErrataLexicalView

namespace DynApproxIdx.Main.NativeErrataRootFromReferences
open RangeTree.RAM
open NativeLexCatalogOrder (Key)
open NativeNumericFormation (wordsAt)
open NativeCompactMajorityStep (rawKeys)
open NativePackedSymbolRouting (arenaEnd model tags ranks other projection buckets queue nodes)

open NativeMergeCatalog (Model)

def program (back : Bool) (cmp : Cmd) :=
  Cmd.seq (NativeErrataLexicalView.program cmp) (NativeOriginalOrderErrataRoot.program back)

def references (xs : List Key) := xs.map Key.descriptor

def SortedView (back : Bool) (g table sorted : ℕ) (xs ys : List Key) (u : NatState) : Prop :=
  xs.Perm ys ∧ AbsoluteMajorityWindow.sorted (rawKeys back ys) ∧
  u.mem 6=g ∧ u.mem (g+24)=sorted ∧ u.mem (g+25)=xs.length ∧ u.mem (g+31)=table ∧
  wordsAt u.mem sorted (references ys) ∧ wordsAt u.mem table (references xs)

structure Input (back : Bool) (σ g h q src dst table pieces depth allowance parts : ℕ)
    (lex : Model) (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol) (xs : List Key) (decode : ℕ→Key) (s : NatState) : Prop where
  wordSize : lex.R=cap σ
  base : lex.g=g
  view : NativeErrataLexicalView.Input lex table src dst (references xs) s
  inverse : ∀ x∈xs,decode x.descriptor=x
  keys : ∀ p∈references xs,(decode p).text back=lex.key p
  next : ∀ sorted ys u,SortedView back g table sorted xs ys u →
    (∀j,128 ≤ j → j≠g+24 → j≠g+25 → NativeErrataLexicalView.Protected lex src dst xs.length j → u.mem j=s.mem j) →
    ∃ I : NatState→Prop,NativeOriginalOrderErrataRoot.Input back σ g h q sorted table pieces depth allowance parts name inv xs ys I u

def Spec : Prop :=
  (∀ (back : Bool) (σ g h q src dst table pieces depth allowance parts : ℕ)
    (lex : Model) (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol) (xs : List Key) (decode : ℕ→Key) (s : NatState),
    Input back σ g h q src dst table pieces depth allowance parts lex name inv xs decode s →
    let n:=xs.length
    let r:=MajorityReference.heavy (rawKeys back xs).toList
    let ts:=xs.map (fun x=>ErrataDivergence.lcp r (x.text back))
    let m:=model (cap σ) g ts
    ∃ (cost base rank keep : ℕ) (x : Key) (ys : List Key) (d : NatState) (order : List ℕ) (trace : List NativeErrataRoutingBuild.Job),
      let keys:=NativeTagProjection.values ts order
      let bs:=NativeGroupNumericTags.buckets keys
      cost ≤ 3*n+5+NativeSortCatalog.Rate lex n*Nat.clog 2 (max 1 n)+
        NativeCompactMajorityControl.work n pieces parts allowance+4+NativeErrataDepthTags.work n pieces parts+
        28+6*n+NativeSortCatalog.Rate m n*Nat.clog 2 (max 1 n)+NativeGroupAndRouteNumericTags.work n ∧
      BEval (cap σ) (program back lex.compare) s cost d ∧ xs.Perm ys ∧
      ys[rank]?=some x ∧ (x.text back).take keep=r ∧ d.mem (g+20)=n ∧ d.mem (g+22)=keep ∧ d.mem (g+24)=table ∧
      (base=ranks g n ∨ base=other g n) ∧ d.mem (g+13)=base ∧ order.Perm (List.range n) ∧ order=NativeStableTagRanks.rankOrder ts ∧ wordsAt d.mem base order ∧
      NativeErrataBuckets.Good bs ∧ NativeErrataBuckets.tags bs=keys ∧
      wordsAt d.mem (buckets g n) (NativeErrataBuckets.records (projection g n) bs) ∧
      wordsAt d.mem (nodes g n) (NativeErrataRouting.image (nodes g n) (NativeErrataRoutingBuild.target bs)) ∧
      NativeErrataRoutingLog.Visits (projection g n) bs
        [(NativeErrataRoutingBuild.rootTask bs (nodes g n),NativeErrataRoutingBuild.target bs)] trace ∧
      trace.length=2*bs.length+1 ∧
      trace.Perm (NativeErrataRoutingLog.jobs (NativeErrataRoutingBuild.rootTask bs (nodes g n)) (NativeErrataRoutingBuild.target bs)) ∧
      wordsAt d.mem (queue g n) (NativeErrataRoutingBuild.data trace) ∧
      (∀j∈trace,NativeErrataRoutingShape.Shape (projection g n) bs j.1 j.2) ∧
      d.input=s.input ∧ d.output=s.output ∧
      ∀ j,128 ≤ j → (j < g ∨ arenaEnd g n ≤ j) → NativeCompactMajorityStep.Held g h q j →
        NativeErrataDepthTags.Held g h q (tags g) n j →
        j≠g+24 → j≠g+25 → j≠g+20 → j≠table+n →
        NativeErrataLexicalView.Protected lex src dst n j → d.mem j=s.mem j) ∧
  ∀back cmp,cmp.room → (program back cmp).room
end DynApproxIdx.Main.NativeErrataRootFromReferences


