-- Prove2me | Definitions.hex_0a.hex_d0.Def_DynApproxIdx_Main_NativeErrataPruneCatalogTasks
-- name    : DynApproxIdx_Main_NativeErrataPruneCatalogTasks
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:34:15.038735+00:00
-- url     : https://prove2.me/theorems/0ad0789c-01b1-58a4-a6ec-04b6b4a49e60
-- title:
--   Prune empty catalog tasks without moving any real lookup coordinates
-- statement:
--   Empty payload tasks can be omitted from physical preparation. The flattened occurrence order and every nonempty catalog offset are identical.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_29.hex_28.Def_DynApproxIdx_Main_NativeErrataCatalogTasks
import Definitions.hex_52.hex_93.Def_DynApproxIdx_Main_IndexedErrataCoordinates

namespace DynApproxIdx.Main.NativeErrataPruneCatalogTasks
open NativeErrataCatalogTasks (Task contents advance rank)
open ErrataBuckets (Entry)

def keep (db : List Entry) : Bool := !db.isEmpty

def data : Task→List Entry
  | .root _ _ db => db
  | .layer _ _ _ db => db

def active (t : Task) := keep (data t)

def prune (edit : Bool) (t : Task) : List (List Entry)×List Task :=
  if active t then
    let next:=advance edit t
    (next.1.filter keep,next.2.filter active)
  else ([],[])

def catalogs (edit : Bool) (t : Task) := (contents edit t).filter keep

def Spec : Prop :=
  (∀ (edit : Bool) (t : Task),
    let next:=prune edit t
    catalogs edit t=next.1++next.2.flatMap (catalogs edit) ∧
    ∀ x∈next.2,active x=true ∧ Prod.Lex (·<·) (·<·) (rank x) (rank t)) ∧
  (∀ (xs : List (List Entry)),(xs.filter keep).flatten=xs.flatten) ∧
  ∀ (db : List Entry) (xs : List (List Entry)),db≠[] → IndexedErrata.offset db (xs.filter keep)=IndexedErrata.offset db xs
end DynApproxIdx.Main.NativeErrataPruneCatalogTasks


