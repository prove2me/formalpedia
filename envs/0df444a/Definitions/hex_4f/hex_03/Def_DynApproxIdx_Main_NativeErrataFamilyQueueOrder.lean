-- Prove2me | Definitions.hex_4f.hex_03.Def_DynApproxIdx_Main_NativeErrataFamilyQueueOrder
-- name    : DynApproxIdx_Main_NativeErrataFamilyQueueOrder
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:43:54.346628+00:00
-- url     : https://prove2.me/theorems/4f03c10b-c191-5974-bc01-c6ba67433dbc
-- title:
--   Match physical staging order with recursive errata catalogs
-- statement:
--   Five staging queues produce the exact pruned successor order for Hamming and edit families.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_60.hex_fc.Def_DynApproxIdx_Main_NativeErrataChildQueues
import Definitions.hex_0a.hex_d0.Def_DynApproxIdx_Main_NativeErrataPruneCatalogTasks

namespace DynApproxIdx.Main.NativeErrataFamilyQueueOrder
open ErrataBuckets (Entry)
open ErrataDivergence (Word copies)
open StaticCatalogs (depthCatalogs groups depthSuffixes symbolBins hierarchy)
open NativeErrataCatalogTasks (Task)
open NativeErrataPruneCatalogTasks (keep active prune)
open NativeErrataChildQueues (Queue finalOrder)
open NativeErrataResidentTaskStack (Resident)
open WeightedGroups (contents)
open BatchedErrata (transform tails)

def lower (budget reach : ℕ) (rows : List (List Entry)) : List Task := (rows.filter keep).map (.root budget reach)
def same (budget lowerReach reach : ℕ) (rows : List (List Entry)) : List Task := (rows.filter keep).map (.layer budget lowerReach reach)

def queues (edit : Bool) (budget lowerReach reach : ℕ) (db : List Entry) : List (List Task) :=
  let majority:=MajorityReference.heavy (db.map Prod.snd)
  let depths:=depthCatalogs majority db
  let ds:=groups depths
  let ss:=depthSuffixes depths
  let syms:=ss.flatMap (fun x=>groups (symbolBins x))
  let rawChildren:=ss.flatMap (fun x=>let bins:=symbolBins x
    (contents (hierarchy bins)).map fun i=>ErrataBuckets.contentsOf bins i.1)
  let fix:=if edit then copies majority else SubstitutionErrata.corrected majority
  [same budget lowerReach reach (rawChildren.map (transform tails)),
   lower budget lowerReach (syms.map (transform tails)),
   lower budget lowerReach (if edit then syms else []),
   lower budget lowerReach ds,
   lower budget lowerReach (ds.map (transform fix))]

def Spec : Prop :=
  (∀ (edit : Bool) (budget lowerReach reach : ℕ) (db : List Entry),keep db=true →
    let next:=prune edit (.layer budget lowerReach (reach+1) db)
    let majority:=MajorityReference.heavy (db.map Prod.snd)
    let ds:=depthCatalogs majority db
    next.1=(db::(groups ds++depthSuffixes ds)).filter keep ∧
    next.2=(queues edit budget lowerReach reach db).reverse.flatten) ∧
  ∀ (edit : Bool) (budget lowerReach reach : ℕ) (db : List Entry) (qs : List Queue) (pending : List Resident),
    keep db=true → (qs.map (fun q=>q.children.map Resident.task))=queues edit budget lowerReach reach db →
    (finalOrder qs pending).map Resident.task=(prune edit (.layer budget lowerReach (reach+1) db)).2++pending.map Resident.task
end DynApproxIdx.Main.NativeErrataFamilyQueueOrder


