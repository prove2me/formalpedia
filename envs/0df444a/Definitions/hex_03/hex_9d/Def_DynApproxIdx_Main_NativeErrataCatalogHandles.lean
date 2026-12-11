-- Prove2me | Definitions.hex_03.hex_9d.Def_DynApproxIdx_Main_NativeErrataCatalogHandles
-- name    : DynApproxIdx_Main_NativeErrataCatalogHandles
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:32:41.769043+00:00
-- url     : https://prove2.me/theorems/039dd8a4-0161-5143-9dbc-f9d2ce98cfa6
-- title:
--   Identify native routing log visits with all static catalog handles
-- statement:
--   The ordered physical task records cover the recursive subtree handles and each nonempty node’s singleton bucket in the exact requested order.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_a5.hex_67.Def_DynApproxIdx_Main_NativeErrataRoutingLog
import Definitions.hex_55.hex_8c.Def_DynApproxIdx_Main_StaticTerminalCatalogs

namespace DynApproxIdx.Main.NativeErrataCatalogHandles
open WeightedGroups GroupRouting NativeErrataRoutingLog
open NativeErrataRoutingBuild (Job)
open NativeErrataRoutingNode (Task)

def handlesOf (j : Job) : List Piece :=
  match j.2 with
  | .empty => [.sub .empty]
  | .node l key r => [.sub (.node l key r),.one key]

def Spec : Prop :=
  (∀ (t : Task) (tree : Tree), (jobs t tree).flatMap handlesOf = StaticCatalogs.handles tree) ∧
  ∀ (tree : Tree), (StaticCatalogs.handles tree).length = 3*(WeightedGroups.contents tree).length+1
end DynApproxIdx.Main.NativeErrataCatalogHandles


