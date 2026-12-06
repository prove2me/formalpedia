-- Prove2me | Definitions.hex_15.hex_fe.Def_SscArrayTree
-- name    : SscArrayTree
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:45.305788+00:00
-- url     : https://prove2.me/theorems/15fe3a50-747e-5c25-a1e7-8fd696509d5c
-- title:
--   Dense-array contraction recursion
-- statement:
--   Finite coefficient arrays for subcall outputs, computed weight and packet tables, depth-first weighted products and divided-difference reconstruction for the full contraction tree.

import Definitions.hex_e7.hex_f3.Def_SscPortTables
import Definitions.hex_14.hex_d7.Def_SscSchedule

namespace Ssc.D1

abbrev SampleBlock (d k p : ℕ) := Vector (Vector (ZMod (2^p)) (d+1)) (k+1)

namespace RingCode

def pointBlock {d k p : ℕ} (low : Vector (ZMod (2^p)) (d+1)) (w : Fin (d+1) → Bool) :
    SampleBlock d k p :=
  constantRow ((residues p).quotient low) k (bitVector w)

end RingCode

/-- Accumulate one dense product per affordable mode word in depth-first order. -/
noncomputable def TileLayout.foldBlocks {K X : Type} [Fintype K] [DecidableEq K] {n a r : ℕ}
    (L : TileLayout K n a r) (ops : RingCode X) (one two : X) (p : ℕ)
    (child : Fin r → ModeCode (L.counts p) p → X) : X :=
  let modes := L.order p
  visitExponents (fun acc xs =>
    let β := readModeWord p modes xs
    let power := ops.power one two (codeWeight (fun g h z => L.tier g h z+1) β)
    let product := (List.finRange r).foldr (fun g b => ops.mul (child g β) b) one
    ops.add acc (ops.mul power product))
    (List.ofFn (fun i => L.tier (modes i).1 (modes i).2.1 (modes i).2.2)) (p-1) [] ops.zero

namespace CallPlacement

variable {f : Polynomial ℤ} {d k : ℕ} {G : PortNetwork (integralTower f (k+1))} (P : CallPlacement G)

/-- Evaluate a binary grid point from recursively returned arrays. The row coefficients
are the ones computed at this point and precision. -/
noncomputable def blockSample (mon : f.Monic) (low : ∀ v, Vector (ZMod (2^v)) (d+1)) (p : ℕ)
    (child : ∀ H : PortNetwork (integralTower f (k+1)), H.edges<G.edges → (v : ℕ) → SampleBlock d k v)
    (shift : Grid P.a) (word : Fin (d+1) → Bool) : SampleBlock d k (nodePrecision P.u G.edges p shift) := by
  classical
  let v := nodePrecision P.u G.edges p shift
  let ops := RingCode.tower (t:=k) v (low v)
  exact if act : activeShift P.u shift then
    let L := P.layout shift act
    let read := RingCode.decodeTower (d:=d) (t:=k) f v
    let scalar := RingCode.towerScalar (t:=k) (low v)
    let z := RingCode.pointBlock (k:=k) (low v) word
    let W := L.matrixCode ops v scalar shift z
    let Q := L.rowCode ops v scalar (fun j => scalar (j:ZMod (2^v))) shift z
    L.foldBlocks ops (scalar 1) (scalar 2) v (fun g β =>
      let H := L.liftedChild G (freezeEntry mon (k+1) v) (fun e j => read (W e j)) (fun e t b => read (Q e t b))
        (P.leftGroup L.coord) (P.rightGroup L.coord) (P.leftPorts L.coord) (P.rightPorts L.coord) g β
      child H (P.shrink L.coord g) v)
  else ops.zero

/-- Build the polynomial at each shift by divided differences on dense arrays. -/
noncomputable def blockJets (mon : f.Monic) (low : ∀ v, Vector (ZMod (2^v)) (d+1)) (p : ℕ)
    (child : ∀ H : PortNetwork (integralTower f (k+1)), H.edges<G.edges → (v : ℕ) → SampleBlock d k v)
    (shift : Grid P.a) : List (SampleBlock d k (nodePrecision P.u G.edges p shift)) :=
  RingCode.towerInterpolant (low _) (P.blockSample mon low p child shift)

/-- Read a jet coefficient directly from the interpolant list, using zero past its end.
The resulting residue occupies the corresponding coordinate of the parent output. -/
noncomputable def blockRecover (mon : f.Monic) (low : ∀ v, Vector (ZMod (2^v)) (d+1)) (p : ℕ)
    (child : ∀ H : PortNetwork (integralTower f (k+1)), H.edges<G.edges → (v : ℕ) → SampleBlock d k v) :
    SampleBlock d k p :=
  let jets := P.blockJets mon low p child
  Vector.ofFn (fun j => Vector.ofFn (fun i => recoverResidues P.u G.edges p (centeredGridRep (packetCenter P.a))
    (fun s b => ((jets s)[b]?.map (fun z => (z.get j).get i)).getD 0)))

end CallPlacement

/-- Edge-decreasing recursion with dense finite-precision values at all internal interfaces.
At leaves, encode the directly contracted value in the same representation. -/
noncomputable def blockTree {f : Polynomial ℤ} (mon : f.Monic) (d k : ℕ)
    (low : ∀ v, Vector (ZMod (2^v)) (d+1))
    (schedule : ℕ → (G : PortNetwork (integralTower f (k+1))) → Option (CallPlacement G))
    (depth : ℕ) (G : PortNetwork (integralTower f (k+1))) (p : ℕ) : SampleBlock d k p :=
  match schedule depth G with
  | none => RingCode.encodeTower d k mon p (towerTransfer (residueHom p) f (k+1) G.value)
  | some P =>
    if 0<p ∧ G.edges*(2*2^P.a-1)<2^(d+1) then
      P.blockRecover mon low p (fun H _ v => blockTree mon d k low schedule (depth+1) H v)
    else RingCode.encodeTower d k mon p (towerTransfer (residueHom p) f (k+1) G.value)
termination_by G.edges

end Ssc.D1


