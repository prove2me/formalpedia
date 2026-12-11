-- Prove2me | Definitions.hex_8d.hex_8d.Def_DynApproxIdx_Main_NativeOperationCompletion
-- name    : DynApproxIdx_Main_NativeOperationCompletion
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T01:24:05.195838+00:00
-- url     : https://prove2.me/theorems/8d8d6057-1324-5392-a5ab-b41a014f5b4e
-- title:
--   Turn two linked instruction traces into an exact completed operation
-- statement:
--   The word-RAM operation completes at the end of the linked fragments with the exact prefix space bound.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_15.hex_d1.Def_DynApproxIdx_Main_NativeRestrictedTrace

namespace DynApproxIdx.Main.NativeOperationCompletion
open DynBrooks
open NativeRestrictedTrace (Trace)

def Spec : Prop :=
  ∀ (w : ℕ) (R : Program) (η : ℕ→BitVec w) (c : Config w) (front body : ℕ) (space : ℝ),
    let u:=run R η c front
    let d:=run R η u body
    IsCompleted R d →
    (∀ j < front,¬IsCompleted R (run R η c j)) →
    (∀ j < body,¬IsCompleted R (run R η u j)) →
    (∀ j ≤ front,LeReal (usedCells (run R η c j)) space) →
    (∀ j ≤ body,LeReal (usedCells (run R η u j)) space) →
    Trace R η c d space (front+body)
end DynApproxIdx.Main.NativeOperationCompletion


