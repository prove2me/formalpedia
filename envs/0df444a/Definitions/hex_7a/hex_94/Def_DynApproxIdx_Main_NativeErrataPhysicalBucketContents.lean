-- Prove2me | Definitions.hex_7a.hex_94.Def_DynApproxIdx_Main_NativeErrataPhysicalBucketContents
-- name    : DynApproxIdx_Main_NativeErrataPhysicalBucketContents
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:36:06.689398+00:00
-- url     : https://prove2.me/theorems/7a94d7e7-8712-5736-b4cb-26e25f7fcf7a
-- title:
--   Tie every physical stable rank window to its exact abstract bucket
-- statement:
--   The selected rank windows preserve every source owner, order and multiplicity. Each physical bucket has exactly the abstract tag and population.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_44.hex_98.Def_DynApproxIdx_Main_NativeStableTagRanks
import Definitions.hex_52.hex_84.Def_DynApproxIdx_Main_NativePublishTerminalCatalog

namespace DynApproxIdx.Main.NativeErrataPhysicalBucketContents
open NativePublishTerminalCatalog (Entry)
open ErrataBuckets (bins weights)
open WeightedGroups (Item mass)

def label (back : Bool) (x : Entry) : ErrataBuckets.Entry := (x.owner,x.key.text back)
def pick (xs : List Entry) (i : ℕ) : Entry := xs[i]?.getD ⟨⟨0,0,[]⟩,0⟩
def window (xs : List Entry) (ids : List ℕ) (bs : List Item) (i : ℕ) :=
  (((ids.drop (mass (bs.take i))).take bs[i]!.2).map (pick xs))
def groups (xs : List Entry) (ids : List ℕ) (bs : List Item) := (List.range bs.length).map (window xs ids bs)

def Spec : Prop :=
  ∀ (back : Bool) (tag : ErrataBuckets.Entry→ℕ) (xs : List Entry),
    let source:=xs.map (label back)
    let keys:=source.map tag
    let ids:=NativeStableTagRanks.rankOrder keys
    let abs:=bins tag source
    let bs:=weights abs
    let dbs:=groups xs ids bs
    NativeErrataBuckets.Good bs → dbs.length=bs.length ∧
      (∀ i (bound : i < abs.length),let db:=window xs ids bs i
        db.map (label back)=abs[i].2 ∧ db.length=bs[i]!.2 ∧
        ∀ x∈db,tag (label back x)=bs[i]!.1) ∧
      (dbs.map List.length).sum=xs.length
end DynApproxIdx.Main.NativeErrataPhysicalBucketContents


