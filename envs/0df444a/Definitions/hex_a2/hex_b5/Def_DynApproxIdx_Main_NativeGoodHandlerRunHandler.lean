-- Prove2me | Definitions.hex_a2.hex_b5.Def_DynApproxIdx_Main_NativeGoodHandlerRunHandler
-- name    : DynApproxIdx_Main_NativeGoodHandlerRunHandler
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T22:29:53.051952+00:00
-- url     : https://prove2.me/theorems/a2b5a0d9-496e-50f1-97ab-12d1b750684b
-- title:
--   RunHandler results satisfy the successful good-handler step contract
-- statement:
--   A run that completes before any earlier completion, stays within the space bound throughout, establishes the next invariant, appends an operation-correct output, and meets the good-tape time bound directly satisfies the successful branch of the good-handler step contract.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Word-RAM operation handling for the fixed-scale dynamic approximate text index.

import Definitions.hex_75.hex_1f.Def_DynApproxIdx_Main_NativeGoodHandlerCore

namespace DynApproxIdx.Main.NativeGoodHandlerRunHandler
open DynBrooks NativeAssembleFixedScale NativeGoodHandlerCore

/-- A completed handler run satisfies the successful branch of the good-handler step contract.
This isolates the run-level result from the operation-specific construction. -/
def Spec : Prop :=
  ∀ {w : ℕ} (R : Program) (η : ℕ → BitVec w) (I : ℕ → Config w → Prop)
    (bad good : Prop) (reentry : Config w → Prop) (i k : ℕ) (T : List ℕ)
    (o : DynApproxIdx.Main.Op) (space budget : ℝ) (c : Config w),
    RunHandler R η I i k T o space budget good c →
    Step R η I bad good reentry i k T o space budget c
end DynApproxIdx.Main.NativeGoodHandlerRunHandler


