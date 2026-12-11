-- Prove2me | Definitions.hex_79.hex_e3.Def_DynApproxIdx_Main_NativeErrataTaskDispatch
-- name    : DynApproxIdx_Main_NativeErrataTaskDispatch
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:37:34.092794+00:00
-- url     : https://prove2.me/theorems/79e340e8-b50a-54ca-8beb-49b57f841fbd
-- title:
--   Dispatch physical errata tasks and lower root budgets into layer jobs
-- statement:
--   The native branch tests the actual kind, budget and reach fields. A positive-budget root is converted and pushed back with the correct mode-specific lower reach.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_7b.hex_98.Def_DynApproxIdx_Main_NativeErrataTaskStackIO

namespace DynApproxIdx.Main.NativeErrataTaskDispatch
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (wordsAt)
open NativeErrataCatalogTasks (Task)
open NativeErrataTaskStackIO (Job ofTask fields layout slot)

def convert (edit : Bool) := cmds [.set 47 1,.set 48 (reg 48-1),.set 49 (reg 50+Expr.lit (if edit then 1 else 0))]
def requeue (edit : Bool) := Cmd.seq (convert edit) NativeErrataTaskStackIO.push

def program (edit : Bool) (sorted leaf family : Cmd) :=
  Cmd.ifLt 0 (reg 47) (.ifLt 0 (reg 50) family leaf) (.ifLt 0 (reg 48) (requeue edit) sorted)

def branch (edit : Bool) (sorted leaf family : Cmd) : Task→Cmd
  | .root 0 _ _ => sorted
  | .root (_+1) _ _ => requeue edit
  | .layer _ _ 0 _ => leaf
  | .layer _ _ (_+1) _ => family

def Spec : Prop :=
  (∀ (edit : Bool) (R base n frame table k reach : ℕ) (rows : List ErrataBuckets.Entry) (s : NatState),
    layout base n frame s → 128 ≤ base → slot base (n+1) < R → frame < R →
    fields.map s.mem=(ofTask table (.root (k+1) reach rows)).words →
    k+1 < R → reach+1 < R → table < R → rows.length < R →
    ∃ d,BEval R (requeue edit) s 13 d ∧ layout base (n+1) frame d ∧
      wordsAt d.mem (slot base n) (ofTask table (.layer k (reach+(if edit then 1 else 0)) reach rows)).words ∧
      d.input=s.input ∧ d.output=s.output ∧
      ∀ j,128 ≤ j → (j < slot base n ∨ slot base (n+1) ≤ j) → d.mem j=s.mem j) ∧
  (∀ (edit : Bool) (sorted leaf family : Cmd) (R table cost : ℕ) (t : Task) (s d : NatState),
    1 < R → fields.map s.mem=(ofTask table t).words → (∀v∈(ofTask table t).words,v < R) →
    BEval R (branch edit sorted leaf family t) s cost d → BEval R (program edit sorted leaf family) s (2+cost) d) ∧
  ∀ edit sorted leaf family,sorted.room → leaf.room → family.room → (program edit sorted leaf family).room
end DynApproxIdx.Main.NativeErrataTaskDispatch


