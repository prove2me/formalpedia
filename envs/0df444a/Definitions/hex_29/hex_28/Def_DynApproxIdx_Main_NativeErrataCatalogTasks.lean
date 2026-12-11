-- Prove2me | Definitions.hex_29.hex_28.Def_DynApproxIdx_Main_NativeErrataCatalogTasks
-- name    : DynApproxIdx_Main_NativeErrataCatalogTasks
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:32:43.28637+00:00
-- url     : https://prove2.me/theorems/2928f3c4-ac97-5d26-aabd-a81ad086e0be
-- title:
--   Expand the recursive catalog constructor in exact static preparation order
-- statement:
--   Both distance modes produce the correct local catalogs and ordered recursive children. The task rank decreases at every expansion.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_4a.hex_60.Def_DynApproxIdx_Main_SubstitutionCoordinates

namespace DynApproxIdx.Main.NativeErrataCatalogTasks
open ErrataBuckets (Entry)
open StaticCatalogs (Family)

inductive Task where
  | root (budget reach : ℕ) (rows : List Entry)
  | layer (lowerBudget lowerReach reach : ℕ) (rows : List Entry)

def prepareFor (edit : Bool) : ℕ→ℕ→List Entry→List (List Entry) :=
  if edit then StaticCatalogs.prepare else SubstitutionCoordinates.prepareH

def layerFor (edit : Bool) (budget lowerReach reach : ℕ) (rows : List Entry) : List (List Entry) :=
  if edit then StaticCatalogs.prepareLayer (StaticCatalogs.prepare budget lowerReach) reach rows
  else SubstitutionCoordinates.prepareLayerH (SubstitutionCoordinates.prepareH budget lowerReach) reach rows

def contents (edit : Bool) : Task→List (List Entry)
  | .root budget reach rows => prepareFor edit budget reach rows
  | .layer budget lowerReach reach rows => layerFor edit budget lowerReach reach rows

def familyFor (edit : Bool) (rows : List Entry) : Family :=
  let majority:=MajorityReference.heavy (rows.map Prod.snd)
  if edit then StaticCatalogs.family majority rows else SubstitutionCoordinates.familyH majority rows

def rank : Task→ℕ×ℕ
  | .root budget reach _ => (2*budget,reach)
  | .layer budget _ reach _ => (2*budget+1,reach)

def advance (edit : Bool) : Task→List (List Entry)×List Task
  | .root 0 _ rows => ([rows.mergeSort (fun a b=>a.2≤b.2)],[])
  | .root (k+1) m rows => ([],[.layer k (m+(if edit then 1 else 0)) m rows])
  | .layer _ _ 0 rows => ([rows],[])
  | .layer k lowerReach (m+1) rows =>
    let f:=familyFor edit rows
    (rows::f.direct,f.lower.map (.root k lowerReach)++f.child.map (.layer k lowerReach m))

def Spec : Prop :=
  ∀ (edit : Bool) (t : Task),
    let next:=advance edit t
    contents edit t=next.1++next.2.flatMap (contents edit) ∧
    ∀ x∈next.2,Prod.Lex (·<·) (·<·) (rank x) (rank t)
end DynApproxIdx.Main.NativeErrataCatalogTasks


