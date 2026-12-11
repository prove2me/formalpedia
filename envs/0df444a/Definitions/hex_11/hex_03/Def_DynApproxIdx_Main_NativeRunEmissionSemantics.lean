-- Prove2me | Definitions.hex_11.hex_03.Def_DynApproxIdx_Main_NativeRunEmissionSemantics
-- name    : DynApproxIdx_Main_NativeRunEmissionSemantics
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T14:38:47.731334+00:00
-- url     : https://prove2.me/theorems/1103bd92-a8c9-552a-9241-90b75577bcaa
-- title:
--   Semantics of retained run boundaries in local emission
-- statement:
--   The local run-pass emitter's merge of the middle and its two retained edge runs equals ordinary run compression after restoring both boundary symbols at their stored multiplicities.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing; run-compression boundary correctness for local patch emission.

import Definitions.hex_61.hex_55.Def_DynApproxIdx_Main_LocalParseSplice
import Definitions.hex_e6.hex_bb.Def_DynApproxIdx_Main_NativeRunBoundaries

namespace DynApproxIdx.Main.NativeRunEmissionSemantics
open NativeRunBoundaries

/-- Materialize a retained external run by repeating its canonical symbol for its stored
multiplicity. -/
def expandRunEdge : Option (ParseSymbol × ℕ) → List ParseSymbol
  | none => []
  | some (x,n) => List.replicate n x

/-- The local emitter's run merge is exactly run compression of the middle with both retained
edge runs restored at their full multiplicities. -/
def Spec : Prop :=
  ∀ (left right : Option (ParseSymbol × ℕ)) (s : List ParseSymbol),
    (∀ x n,left=some (x,n) → 0<n) → (∀ x n,right=some (x,n) → 0<n) →
    LocalParseSplice.emit FragmentPass.runs left right s =
      runLevel (expandRunEdge left ++ s ++ expandRunEdge right)
end DynApproxIdx.Main.NativeRunEmissionSemantics


