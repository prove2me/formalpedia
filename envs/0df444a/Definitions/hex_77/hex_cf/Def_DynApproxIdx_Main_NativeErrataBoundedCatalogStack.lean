-- Prove2me | Definitions.hex_77.hex_cf.Def_DynApproxIdx_Main_NativeErrataBoundedCatalogStack
-- name    : DynApproxIdx_Main_NativeErrataBoundedCatalogStack
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:53:07.609057+00:00
-- url     : https://prove2.me/theorems/77cfc88e-acca-542b-8892-466c73372a56
-- title:
--   Bound the complete recursive catalog execution by its prepared rows
-- statement:
--   The native loop follows the pruned task trace and its total instruction budget is controlled by one per-row branch bound.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_e0.hex_48.Def_DynApproxIdx_Main_NativeErrataTraceCharge

namespace DynApproxIdx.Main.NativeErrataBoundedCatalogStack
open RangeTree.RAM
open ErrataBuckets (Entry)
open NativeErrataTaskStackIO (layout slot fields)
open NativeErrataPruneCatalogTasks (active prune)
open NativeErrataResidentTaskStack (Resident Stored descriptor)
open NativeErrataRunCatalogStack (program logical pending Trace)
open NativeErrataCatalogStack (potential)
open NativeErrataTraceCharge (weight rows)

structure Input (edit : Bool) (R base frame : ℕ) (sorted leaf family : Cmd)
    (I : List (List Entry)→List Resident→NatState→Prop) (done : List (List Entry))
    (stack : List Resident) (s : NatState) (rate : ℕ) : Prop where
  baseLow : 128 ≤ base
  frameFit : frame<R
  start : I done stack s
  live : ∀x∈stack,active x.task=true
  memory : ∀ds xs u,I ds xs u → layout base xs.length frame u ∧ Stored base u xs ∧ slot base xs.length<R ∧
    ∀ x∈xs,∀ v∈(descriptor x).words,v<R
  afterPop : ∀ds x xs u v,I ds (x::xs) u →
    layout base xs.length frame v → Stored base v xs → fields.map v.mem=(descriptor x).words →
    v.input=u.input → v.output=u.output → (∀j,128 ≤ j → v.mem j=u.mem j) →
    ∃ (cost : ℕ) (d : NatState) (children : List Resident),
      cost≤rate*(1+weight edit x) ∧ BEval R (NativeErrataTaskDispatch.branch edit sorted leaf family x.task) v cost d ∧
      logical children=(prune edit x.task).2 ∧ I (ds++(prune edit x.task).1) (children++xs) d ∧
      d.input=v.input ∧ d.output=v.output

def Spec : Prop :=
  ∀ (edit : Bool) (R base frame : ℕ) (sorted leaf family : Cmd)
    (I : List (List Entry)→List Resident→NatState→Prop) (done : List (List Entry))
    (stack : List Resident) (s : NatState) (rate : ℕ),Input edit R base frame sorted leaf family I done stack s rate →
    ∃ (cost : ℕ) (d : NatState) (trace : List (Resident×ℕ)),
      cost≤(26+3*rate)*rows edit stack+1 ∧ BEval R (program edit sorted leaf family) s cost d ∧
      Trace edit stack trace ∧ trace.length≤potential edit (logical stack) ∧
      I (done++pending edit stack) [] d ∧ layout base 0 frame d ∧ d.input=s.input ∧ d.output=s.output
end DynApproxIdx.Main.NativeErrataBoundedCatalogStack


