-- Prove2me | Definitions.hex_4a.hex_60.Def_DynApproxIdx_Main_SubstitutionCoordinates
-- name    : DynApproxIdx_Main_SubstitutionCoordinates
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:24:19.33045+00:00
-- url     : https://prove2.me/theorems/4a60fbcd-2a9b-5c9b-8231-7bb7ea64f948
-- title:
--   Query-independent catalog coordinates for substitution-only errata queries
-- statement:
--   An explicit offline catalog family and subsequent query intervals realize Hamming-prefix matching on fixed terminal coordinates. The incidence count equals the exact number of projected output entries and is at most the initial identifier multiplicity. For distinct identifiers this is at most one regardless of the budget.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2, one-sided substitution terminal intervals.

import Definitions.hex_71.hex_89.Def_DynApproxIdx_Main_SubstitutionErrata
import Definitions.hex_52.hex_93.Def_DynApproxIdx_Main_IndexedErrataCoordinates
namespace DynApproxIdx.Main.SubstitutionCoordinates
open ErrataDivergence ErrataBuckets ErrataQueries BatchedErrata StaticCatalogs SubstitutionErrata
open WeightedGroups IndexedErrata

def familyH (r : Word) (db : List Entry) : Family :=
  let depths := depthCatalogs r db
  let ds := groups depths
  let ss := depthSuffixes depths
  let syms := ss.flatMap (fun x => groups (symbolBins x))
  let rawChildren := ss.flatMap fun x =>
    let bs := symbolBins x
    (contents (hierarchy bs)).map fun i => contentsOf bs i.1
  ⟨ds++ss,ds.map (transform (corrected r)) ++ ds ++ syms.map (transform tails),
   rawChildren.map (transform tails)⟩

def prepareLayerH (lower : List Entry → List (List Entry)) : ℕ → List Entry → List (List Entry)
  | 0,db => [db]
  | m+1,db =>
    let f := familyH (MajorityReference.heavy (db.map Prod.snd)) db
    [db] ++ f.direct ++ f.lower.flatMap lower ++ f.child.flatMap (prepareLayerH lower m)

def prepareH : ℕ → ℕ → List Entry → List (List Entry)
  | 0,_,db => [db.mergeSort fun x y => x.2 ≤ y.2]
  | k+1,m,db => prepareLayerH (prepareH k m) m db

def coordsH (k m : ℕ) (db : List Entry) (id : ℕ) :=
  positions id 0 (prepareH k m db).flatten

def windowsH (k m : ℕ) (db : List Entry) (p : Word) :=
  (locateH k p db).map (window (prepareH k m db))
end DynApproxIdx.Main.SubstitutionCoordinates


