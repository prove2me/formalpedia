-- Prove2me | Definitions.hex_38.hex_bb.Def_SscTreeCalls
-- name    : SscTreeCalls
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:54.493275+00:00
-- url     : https://prove2.me/theorems/38bb2a04-97dd-5da1-b8a9-461e4b9abc9b
-- title:
--   Calls reachable from a lifted D.1 input
-- statement:
--   The relation follows the selected placements and their actual numbered children with creation-time entries. It also includes every possible sample value and exponent code.

import Definitions.hex_14.hex_d7.Def_SscSchedule

namespace Ssc.D1

namespace CallPlacement

variable {f : Polynomial ℤ} {ell : ℕ} {G : PortNetwork (integralTower f ell)} (P : CallPlacement G)

/-- The graph passed to the child callback of the recursive sample. -/
noncomputable def sampleChild (mon : f.Monic) (p : ℕ) (t : Grid P.a) (act : activeShift P.u t)
    (z : modularTower f ell (nodePrecision P.u G.edges p t)) (g : Fin 64)
    (β : ModeCode ((P.layout t act).counts (nodePrecision P.u G.edges p t)) (nodePrecision P.u G.edges p t)) :
    PortNetwork (integralTower f ell) :=
  let L := P.layout t act
  let v := nodePrecision P.u G.edges p t
  let W := portWeight (scalarToSample f ell v) P.place t z
  L.liftedChild G (freezeEntry mon ell v) W (L.kernelTable v W) (P.leftGroup L.coord) (P.rightGroup L.coord)
    (P.leftPorts L.coord) (P.rightPorts L.coord) g β

end CallPlacement

/-- Reachability under the paper's schedule. Allowing all sample values and all mode codes
also covers values never requested by the interpolation and traversal routines. -/
inductive TreeCall {f : Polynomial ℤ} (mon : f.Monic) (I : Input) (entry : Entry I) :
    ℕ → PortNetwork (integralTower f I.ell) → ℕ → Prop where
  | root : TreeCall mon I entry 0 (rootNetwork I entry mon) I.prec
  | child {d G p} (parent : TreeCall mon I entry d G p) (P : CallPlacement G) (chosen : choosePlacement I.s d G=some P)
      (passed : 0<p ∧ G.edges*(2*2^P.a-1)<2^f.natDegree) (t : Grid P.a) (active : activeShift P.u t)
      (z : modularTower f I.ell (nodePrecision P.u G.edges p t)) (g : Fin 64)
      (β : ModeCode ((P.layout t active).counts (nodePrecision P.u G.edges p t)) (nodePrecision P.u G.edges p t)) :
      TreeCall mon I entry (d+1) (P.sampleChild mon p t active z g β) (nodePrecision P.u G.edges p t)

end Ssc.D1


