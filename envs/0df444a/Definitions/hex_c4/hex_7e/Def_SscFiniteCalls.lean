-- Prove2me | Definitions.hex_c4.hex_7e.Def_SscFiniteCalls
-- name    : SscFiniteCalls
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:38.731487+00:00
-- url     : https://prove2.me/theorems/c47e47ee-d17a-5615-99be-06416237916c
-- title:
--   Reachable calls of the computed dense-array algorithm
-- statement:
--   The explicit child network at a binary sample and the reachable calls of the checked greedy schedule.

import Definitions.hex_5c.hex_34.Def_SscFiniteTree

namespace Ssc.D1

namespace CallPlacement

variable {f : Polynomial ℤ} {d k : ℕ} {G : PortNetwork (integralTower f (k+1))} (P : CallPlacement G)

/-- The graph given to a child callback in `blockSample` at one binary sample word. -/
noncomputable def blockChild (mon : f.Monic) (low : ∀ v, Vector (ZMod (2^v)) (d+1)) (p : ℕ)
    (shift : Grid P.a) (act : activeShift P.u shift) (w : Fin (d+1) → Bool) (g : Fin 64)
    (β : ModeCode ((P.layout shift act).counts (nodePrecision P.u G.edges p shift)) (nodePrecision P.u G.edges p shift)) :
    PortNetwork (integralTower f (k+1)) :=
  let L := P.layout shift act
  let v := nodePrecision P.u G.edges p shift
  let read := RingCode.decodeTower (d:=d) (t:=k) f v
  let ops := RingCode.tower (t:=k) v (low v)
  let scalar := RingCode.towerScalar (t:=k) (low v)
  let z := RingCode.pointBlock (k:=k) (low v) w
  let W := L.matrixCode ops v scalar shift z
  let Q := L.rowCode ops v scalar (fun h => scalar (h:ZMod (2^v))) shift z
  L.liftedChild G (freezeEntry mon (k+1) v) (fun e j => read (W e j)) (fun e tile b => read (Q e tile b))
    (P.leftGroup L.coord) (P.rightGroup L.coord) (P.leftPorts L.coord) (P.rightPorts L.coord) g β

end CallPlacement

/-- All calls allowed by the computed schedule and actual sample/child formula.
The superset using every mode code also bounds the affordable codes traversed by the fold. -/
inductive FiniteCall {f : Polynomial ℤ} (mon : f.Monic) (d k s : ℕ) (low : ∀ v, Vector (ZMod (2^v)) (d+1))
    (root : PortNetwork (integralTower f (k+1))) (prec : ℕ) : ℕ → PortNetwork (integralTower f (k+1)) → ℕ → Prop where
  | start : FiniteCall mon d k s low root prec 0 root prec
  | next {depth G p} (parent : FiniteCall mon d k s low root prec depth G p)
      (P : CallPlacement G) (chosen : greedySchedule s depth G=some P)
      (bound : 0<p ∧ G.edges*(2*2^P.a-1)<2^(d+1)) (t : Grid P.a) (act : activeShift P.u t)
      (w : Fin (d+1) → Bool) (g : Fin 64)
      (β : ModeCode ((P.layout t act).counts (nodePrecision P.u G.edges p t)) (nodePrecision P.u G.edges p t)) :
      FiniteCall mon d k s low root prec (depth+1) (P.blockChild mon low p t act w g β) (nodePrecision P.u G.edges p t)

end Ssc.D1


