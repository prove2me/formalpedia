-- Prove2me | Definitions.hex_32.hex_9d.Def_DynApproxIdx_Main_MeasuredAnchorPositionTransport
-- name    : DynApproxIdx_Main_MeasuredAnchorPositionTransport
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T19:37:16.45869+00:00
-- url     : https://prove2.me/theorems/329df16b-abfa-5025-a93b-f186bc4b78df
-- title:
--   Stable raw coordinates of real measured anchor edits
-- statement:
--   Translate the surviving positions of immutable dictionary blocks at the exact raw boundary of the measured recompression patch.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_3e.hex_45.Def_DynApproxIdx_Main_MeasuredAnchorCatalogEdit
import Definitions.hex_ff.hex_5f.Def_DynApproxIdx_Main_FrozenAnchorCoordinates

namespace DynApproxIdx.Main.MeasuredAnchorPositionTransport
open AnchorCatalog IndexedAnchorRows FrozenAnchorCoordinates

def rowVolume (rows : Rows) := weight (rows.map packed)

def rawCenter (pre : Rows) (row : Row) (j : ℕ) := rowVolume pre+(j+1)*row.1.spell.length

/-- All immutable dictionary blocks at this parse level use the same raw
cutoff read from the measured run tree of the current text version. -/
def motion (o : Op) (pivot : ℕ) : List (Bool×ℕ) :=
  match o with
  | .ins _ _ => [(true,pivot)]
  | .del _ => [(false,pivot)]
  | .qry _ _ => []

end DynApproxIdx.Main.MeasuredAnchorPositionTransport


