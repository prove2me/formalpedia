-- Prove2me | Definitions.hex_f8.hex_1f.Def_DynApproxIdx_Main_NativeErrataCorrectedBucketMeaning
-- name    : DynApproxIdx_Main_NativeErrataCorrectedBucketMeaning
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:46:11.184803+00:00
-- url     : https://prove2.me/theorems/f81f0904-9852-5f58-b6fe-76918e6b7f95
-- title:
--   Identify corrected physical bucket weights with exact abstract edit copies
-- statement:
--   The materialized copy populations, including zero, are the precise weights of the transformed abstract depth buckets.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_cc.hex_1a.Def_DynApproxIdx_Main_NativeErrataPackedCorrectedBank
import Definitions.hex_84.hex_55.Def_DynApproxIdx_Main_NativeErrataTransformBuckets
import Definitions.hex_7a.hex_94.Def_DynApproxIdx_Main_NativeErrataPhysicalBucketContents

namespace DynApproxIdx.Main.NativeErrataCorrectedBucketMeaning
open NativeLexCatalogOrder (Key)
open NativePublishTerminalCatalog (Entry)
open NativeErrataPhysicalBucketContents (label)
open NativeErrataPackedCorrectedBank (items)
open ErrataBuckets (weights Bucket)
open NativeErrataTransformBuckets (rows)

def transform (back edit : Bool) (ref : Key) :=
  if edit then ErrataDivergence.copies (ref.text back) else SubstitutionErrata.corrected (ref.text back)

def Spec : Prop :=
  ∀ (back edit : Bool) (ref : Key) (groups : List (List Entry)) (bs : List Bucket),
    groups.length=bs.length → NativeErrataSliceCopies.valid back ref.slices →
    (∀ db∈groups,∀x∈db,NativeErrataSliceCopies.valid back x.key.slices) →
    (∀ i (bound : i < bs.length),groups[i]!.map (label back)=bs[i].2) →
    items back edit ref (weights bs) groups=weights (rows (transform back edit ref) bs)
end DynApproxIdx.Main.NativeErrataCorrectedBucketMeaning


