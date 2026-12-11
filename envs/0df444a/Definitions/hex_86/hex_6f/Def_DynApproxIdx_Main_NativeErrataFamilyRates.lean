-- Prove2me | Definitions.hex_86.hex_6f.Def_DynApproxIdx_Main_NativeErrataFamilyRates
-- name    : DynApproxIdx_Main_NativeErrataFamilyRates
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:57:37.207752+00:00
-- url     : https://prove2.me/theorems/866f37b9-50e8-5bc3-8407-51fc4730e930
-- title:
--   Bound the principal native errata family stages per input row
-- statement:
--   The original routing, suffix allocation, corrected buckets and both handle traversals have explicit affine bounds in the physical populations. Their rates depend on the comparison, slice and logarithmic bounds.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_d7.hex_1a.Def_DynApproxIdx_Main_NativeErrataFamilyTask
import Definitions.hex_b4.hex_26.Def_DynApproxIdx_Main_NativeErrataRoutingPassBounds

namespace DynApproxIdx.Main.NativeErrataFamilyRates
open NativeLexCatalogOrder (Key)
open NativeMergeCatalog (Model)
open NativePublishTerminalCatalog (Entry)
open NativeErrataPayloadInvoke (Header)
open NativeErrataRoutingPassBounds (factor)

def groupRate (L : ℕ) := 28+2*(26+8*L)
def rootRate (x : NativeErrataPreparedFamilyRoot.Layout) (lex : Model) (L : ℕ) :=
  123+2*(x.pieces+4)*x.parts+(lex.budget+46)*L+(x.allowance+6)*(1+2*L)+groupRate L
def suffixRate (x : NativeErrataAllocateDepthSuffix.Layout) (h : Header) (L : ℕ) :=
  factor h.stride+15*x.parts+4*x.height+142+24*L+groupRate L
def symbolRate (stride L : ℕ) :=
  2*419+28+(3+factor stride)*(L+1)+(3+2*factor stride)
def depthRate (L : ℕ) := 2*307+26+17*(L+2)
def bucketRate (h : Header) := factor h.stride+44

def Spec : Prop :=
  (∀ (back : Bool) (x : NativeErrataPreparedFamilyRoot.Layout) (lex : Model) (xs : List Key) (L : ℕ),
    Nat.clog 2 (xs.length+1)≤L → NativeErrataPreparedFamilyRoot.rootWork back x lex xs ≤ rootRate x lex L*(xs.length+1)) ∧
  (∀ (back : Bool) (x : NativeErrataAllocateDepthSuffix.Layout) (h : Header) (majority : Key) (depth : ℕ) (db : List Entry) (L : ℕ),
    Nat.clog 2 (db.length+1)≤L →
    NativeErrataAllocateDepthSuffix.work back x h majority depth db+14*db.length+17 ≤ suffixRate x h L*(db.length+1)) ∧
  (∀ (n h log stride L : ℕ),h ≤ L+1 → log ≤ 2*n+1 →
    NativeErrataRoutingPassBounds.symbolBound stride n h log ≤ symbolRate stride L*(n+1) ∧
    NativeErrataRoutingPassBounds.depthBound n h log ≤ depthRate L*(n+1)) ∧
  ∀ (h : Header) (dbs : List (List Entry)),
    ((dbs.map (NativeErrataBucketPass.budget h)).sum) ≤ bucketRate h*((dbs.map List.length).sum+dbs.length)
end DynApproxIdx.Main.NativeErrataFamilyRates


