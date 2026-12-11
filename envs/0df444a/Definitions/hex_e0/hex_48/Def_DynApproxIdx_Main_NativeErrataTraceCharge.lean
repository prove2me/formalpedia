-- Prove2me | Definitions.hex_e0.hex_48.Def_DynApproxIdx_Main_NativeErrataTraceCharge
-- name    : DynApproxIdx_Main_NativeErrataTraceCharge
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:52:05.708886+00:00
-- url     : https://prove2.me/theorems/e0483d1c-7be9-5c42-9b7b-f209d4393a33
-- title:
--   Charge the native task trace to the total prepared rows
-- statement:
--   The exact prepared-row mass is the sum of rows published by the task trace. A per-task linear bound in this mass yields a whole-program bound.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_33.hex_e0.Def_DynApproxIdx_Main_NativeErrataRunCatalogStack

namespace DynApproxIdx.Main.NativeErrataTraceCharge
open NativeErrataCatalogTasks (Task)
open NativeErrataResidentTaskStack (Resident)
open NativeErrataRunCatalogStack (Trace logical pending)
open NativeErrataPruneCatalogTasks (prune)
open NativeErrataCatalogStack (potential)

def weight (edit : Bool) (x : Resident) := (prune edit x.task).1.flatten.length
def rows (edit : Bool) (stack : List Resident) := (pending edit stack).flatten.length
def debit (edit : Bool) (trace : List (Resident×ℕ)) := (trace.map fun x=>weight edit x.1).sum
def charged (edit : Bool) (trace : List (Resident×ℕ)) := (trace.map fun x=>1+weight edit x.1).sum

def Spec : Prop :=
  (∀ (edit : Bool) (stack : List Resident) (trace : List (Resident×ℕ)),
    Trace edit stack trace → debit edit trace=rows edit stack) ∧
  ∀ (edit : Bool) (stack : List Resident) (trace : List (Resident×ℕ)) (C : ℕ),
    Trace edit stack trace → trace.length ≤ potential edit (logical stack) →
    (∀ x∈trace,x.2≤C*(1+weight edit x.1)) →
    charged edit trace ≤ 3*rows edit stack ∧
    (trace.map fun x=>13+x.2).sum+1 ≤ (26+3*C)*rows edit stack+1
end DynApproxIdx.Main.NativeErrataTraceCharge


