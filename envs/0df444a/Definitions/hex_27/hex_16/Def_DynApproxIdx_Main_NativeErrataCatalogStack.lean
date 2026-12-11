-- Prove2me | Definitions.hex_27.hex_16.Def_DynApproxIdx_Main_NativeErrataCatalogStack
-- name    : DynApproxIdx_Main_NativeErrataCatalogStack
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:35:50.494554+00:00
-- url     : https://prove2.me/theorems/271677ed-a0c2-592f-b587-bcf7db8db054
-- title:
--   Bound the ordered recursive task stack by true catalog rows
-- statement:
--   A depth-first stack emits exactly the pruned static catalog sequence. Its total steps are at most twice the number of prepared rows.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_0a.hex_d0.Def_DynApproxIdx_Main_NativeErrataPruneCatalogTasks

namespace DynApproxIdx.Main.NativeErrataCatalogStack
open NativeErrataCatalogTasks (Task)
open NativeErrataPruneCatalogTasks (catalogs prune active)
open ErrataBuckets (Entry)

def penalty : Task→ℕ
  | .root _ _ _ => 0
  | .layer _ _ _ _ => 1

def credit (edit : Bool) (t : Task) := 2*(catalogs edit t).length-penalty t

def potential (edit : Bool) (ts : List Task) := (ts.map (credit edit)).sum

def run (edit : Bool) : ℕ→List Task→List (List Entry)×List Task
  | _,[] => ([],[])
  | 0,t::ts => ([],t::ts)
  | fuel+1,t::ts =>
    let next:=prune edit t
    let rest:=run edit fuel (next.2++ts)
    (next.1++rest.1,rest.2)

def Spec : Prop :=
  (∀ (edit : Bool) (t : Task),active t=true → potential edit (prune edit t).2 < credit edit t) ∧
  (∀ (edit : Bool) (ts : List Task) (fuel : ℕ),
    (∀ t∈ts,active t=true) → potential edit ts ≤ fuel → run edit fuel ts=(ts.flatMap (catalogs edit),[])) ∧
  ∀ (edit : Bool) (ts : List Task),potential edit ts ≤ 2*(ts.flatMap (catalogs edit)).flatten.length
end DynApproxIdx.Main.NativeErrataCatalogStack


