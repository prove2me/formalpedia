-- Prove2me | Definitions.hex_84.hex_eb.Def_SscBranchSelection
-- name    : SscBranchSelection
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:24:40.517624+00:00
-- url     : https://prove2.me/theorems/84ebc709-82c9-5bba-94a6-9982b7767c85
-- title:
--   The contraction requested by a child call
-- statement:
--   Define the integer-precision child graph associated with the exponent tuple and binary sample.

import Definitions.hex_c4.hex_7e.Def_SscFiniteCalls
import Definitions.hex_b1.hex_a5.Def_SscVisitGraph
import Definitions.hex_c4.hex_f8.Def_SscCheckedChild
import Definitions.hex_0f.hex_ae.Def_SscNodeFrame

namespace Ssc.D1.BranchSelection

open NodeFrame

def node {I entry d k} {w : Fin (d+1)→Bool} {mon} (D : VisitGraph.Description I entry w mon k) (depth p : ℕ) : Node :=
  ⟨VisitGraph.directory D,depth,p⟩

theorem edgeCount {I entry d k} {w : Fin (d+1)→Bool} {mon} (D : VisitGraph.Description I entry w mon k) (depth p : ℕ) :
    M (node D depth p)=D.graph.edges := (EndpointMachine.fields _ _ _ _ _).1

variable {f : Polynomial ℤ} {d k} {G : PortNetwork (integralTower f (k+1))}

noncomputable def lift (P : CallPlacement G) (mon : f.Monic) (w : Fin (d+1)→Bool) (v : ℕ)
    (t : Grid P.a) (act : activeShift P.u t) (z : Fin (d+1)→Bool) (g : Fin 64) (xs : List ℕ) :=
  let L := P.layout t act
  let low := RingCode.bitVector (p:=v) w
  let read := RingCode.decodeTower (d:=d) (t:=k) f v
  let ops := RingCode.tower (t:=k) v low
  let scalar := RingCode.towerScalar (t:=k) low
  let z' := RingCode.pointBlock (k:=k) low z
  let W := L.matrixCode ops v scalar t z'
  let Q := L.rowCode ops v scalar (fun h=>scalar (h:ZMod (2^v))) t z'
  L.liftedChild G (freezeEntry mon (k+1) v) (fun e j=>read (W e j)) (fun e tile j=>read (Q e tile j))
    (P.leftGroup L.coord) (P.rightGroup L.coord) (P.leftPorts L.coord) (P.rightPorts L.coord) g (readModeWord v (GlobalModeTape.order L) xs)

theorem atPrecision (P : CallPlacement G) (mon : f.Monic) (w : Fin (d+1)→Bool) (p : ℕ)
    (t : Grid P.a) (act : activeShift P.u t) (z : Fin (d+1)→Bool) (g : Fin 64) (xs : List ℕ) :
    lift P mon w (nodePrecision P.u G.edges p t) t act z g xs=
    P.blockChild mon (fun v=>RingCode.bitVector (p:=v) w) p t act z g (readModeWord _ (GlobalModeTape.order (P.layout t act)) xs) := rfl

end Ssc.D1.BranchSelection


