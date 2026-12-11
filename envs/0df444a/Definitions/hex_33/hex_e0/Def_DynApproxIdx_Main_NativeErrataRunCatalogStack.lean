-- Prove2me | Definitions.hex_33.hex_e0.Def_DynApproxIdx_Main_NativeErrataRunCatalogStack
-- name    : DynApproxIdx_Main_NativeErrataRunCatalogStack
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:39:15.421475+00:00
-- url     : https://prove2.me/theorems/33e06bc6-6091-5ad4-8319-b7d2b0f7a58e
-- title:
--   Execute the recursive static catalog task stack in physical depth-first order
-- statement:
--   A native while loop pops actual records, dispatches each task, and follows the exact pruned static preparation sequence. The proof records actual per-task costs.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_79.hex_e3.Def_DynApproxIdx_Main_NativeErrataTaskDispatch
import Definitions.hex_53.hex_52.Def_DynApproxIdx_Main_NativeErrataResidentTaskStack
import Definitions.hex_27.hex_16.Def_DynApproxIdx_Main_NativeErrataCatalogStack

namespace DynApproxIdx.Main.NativeErrataRunCatalogStack
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeErrataCatalogTasks (Task)
open NativeErrataPruneCatalogTasks (catalogs prune active)
open NativeErrataCatalogStack (potential)
open NativeErrataTaskStackIO (layout slot pop fields)
open NativeErrataResidentTaskStack (Resident Stored descriptor)
open ErrataBuckets (Entry)

def program (edit : Bool) (sorted leaf family : Cmd) :=
  Cmd.whileLt 0 (reg 61) (.seq pop (NativeErrataTaskDispatch.program edit sorted leaf family))

def logical (stack : List Resident) := stack.map Resident.task

def pending (edit : Bool) (stack : List Resident) := (logical stack).flatMap (catalogs edit)

inductive Trace (edit : Bool) : List Resident → List (Resident×ℕ) → Prop where
  | done : Trace edit [] []
  | step (x : Resident) (stack children : List Resident) (cost : ℕ) (trace : List (Resident×ℕ)) :
      logical children=(prune edit x.task).2 → Trace edit (children++stack) trace →
      Trace edit (x::stack) ((x,cost)::trace)

structure Input (edit : Bool) (R base frame : ℕ) (sorted leaf family : Cmd)
    (I : List (List Entry)→List Resident→NatState→Prop) (done : List (List Entry))
    (stack : List Resident) (s : NatState) : Prop where
  baseLow : 128 ≤ base
  frameFit : frame < R
  start : I done stack s
  live : ∀ x∈stack,active x.task=true
  memory : ∀ ds xs u,I ds xs u →
    layout base xs.length frame u ∧ Stored base u xs ∧ slot base xs.length < R ∧
    ∀ x∈xs,∀ v∈(descriptor x).words,v < R
  afterPop : ∀ ds x xs u v,I ds (x::xs) u →
    layout base xs.length frame v → Stored base v xs → fields.map v.mem=(descriptor x).words →
    v.input=u.input → v.output=u.output → (∀j,128 ≤ j → v.mem j=u.mem j) →
    ∃ (cost : ℕ) (d : NatState) (children : List Resident),
      BEval R (NativeErrataTaskDispatch.branch edit sorted leaf family x.task) v cost d ∧
      logical children=(prune edit x.task).2 ∧ I (ds++(prune edit x.task).1) (children++xs) d ∧
      d.input=v.input ∧ d.output=v.output

def Spec : Prop :=
  (∀ (edit : Bool) (R base frame : ℕ) (sorted leaf family : Cmd)
    (I : List (List Entry)→List Resident→NatState→Prop) (done : List (List Entry))
    (stack : List Resident) (s : NatState),Input edit R base frame sorted leaf family I done stack s →
    ∃ (d : NatState) (trace : List (Resident×ℕ)),
      BEval R (program edit sorted leaf family) s ((trace.map (fun x=>13+x.2)).sum+1) d ∧
      Trace edit stack trace ∧ trace.length ≤ potential edit (logical stack) ∧
      I (done++pending edit stack) [] d ∧ layout base 0 frame d ∧ d.input=s.input ∧ d.output=s.output) ∧
  ∀ edit sorted leaf family,sorted.room → leaf.room → family.room → (program edit sorted leaf family).room
end DynApproxIdx.Main.NativeErrataRunCatalogStack


