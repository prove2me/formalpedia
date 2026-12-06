-- Prove2me | Definitions.hex_08.hex_9d.Def_SscRecursiveNetwork
-- name    : SscRecursiveNetwork
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:05.763112+00:00
-- url     : https://prove2.me/theorems/089d945d-6efe-58b1-9e61-666e72273358
-- title:
--   Recursive ordered tensor networks
-- statement:
--   The recursive graph retains old vertex functions and uses canonical coordinate representatives for new packet entries.

import Definitions.hex_5c.hex_c1.Def_SscPackedRecovery
import Definitions.hex_57.hex_e5.Def_SscChildNetwork

namespace Ssc.D1

noncomputable def coordinateValue {R : Type} [CommRing R] {f : Polynomial R} (mon : f.Monic) (ell : ℕ)
    (coords : ℕ → ℕ → R) : CoefficientTower f ell :=
  fromCoordinates (Polynomial.monic_X_pow ell) (fun j => fromCoordinates mon (coords j))

/-- Freeze an entry at creation time, using its least nonnegative coordinates as integers. -/
noncomputable def freezeEntry {f : Polynomial ℤ} (mon : f.Monic) (ell bits : ℕ)
    (x : modularTower f ell bits) : integralTower f ell :=
  coordinateValue (mon.map _) ell (fun j i => ((towerCoordinate (mon.map _) ell x j i).val : dyadicIntegers))

/-- The ordered graph and its vertex functions at a recursive contraction call. -/
structure PortNetwork (R : Type) where
  edges : ℕ
  left : ℕ
  right : ℕ
  leftPort : Fin left → List (Fin edges)
  rightPort : Fin right → List (Fin edges)
  leftEntry : Fin left → List Bool → R
  rightEntry : Fin right → List Bool → R

namespace PortNetwork

def value {R : Type} [CommRing R] (G : PortNetwork R) : R :=
  ∑ x : Fin G.edges → Bool, vertexProduct G.leftPort G.leftEntry x * vertexProduct G.rightPort G.rightEntry x

def Valid {R : Type} (G : PortNetwork R) (Δ : ℕ) : Prop :=
  ((List.finRange G.left).flatMap G.leftPort).Perm (List.finRange G.edges) ∧
  ((List.finRange G.right).flatMap G.rightPort).Perm (List.finRange G.edges) ∧
  (∀ v, (G.leftPort v).length≤Δ) ∧ (∀ v, (G.rightPort v).length≤Δ)

end PortNetwork

namespace TileLayout

variable {K R A : Type} [Fintype K] [DecidableEq K] [CommRing R] {a r p : ℕ}
    (G : PortNetwork A) (L : TileLayout K G.edges a r)

/-- Retained vertices keep their creation-time functions. Only newly introduced packet
vertices use the current precision to freeze their entries. -/
noncomputable def liftedChild (freeze : R → A) (W : Fin G.edges → Fin G.edges → R)
    (Q : Fin G.edges → L.Addresses → ℕ → R)
    (lv : Fin G.left → Fin r) (rv : Fin G.right → Fin r)
    (lr : ∀ v, ∀ e∈G.leftPort v, L.rowSide e=lv v) (rr : ∀ v, ∀ e∈G.rightPort v, L.colSide e=rv v)
    (g : Fin r) (β : ModeCode (L.counts p) p) : PortNetwork A :=
  let old := (Fintype.equivFin (OldVertices lv rv g)).symm
  let packet := (Fintype.equivFin K).symm
  ⟨L.edgeCount g,_,_,
   fun v => L.retainedPorts lv rv G.leftPort G.rightPort lr rr g (old v),
   fun k => L.packetPortList g (packet k),
   fun v => oldEntry lv rv G.leftEntry G.rightEntry g (old v),
   fun k bits => freeze (L.packetScalar W Q g β (packet k) (L.packetCode g (packet k) bits))⟩

end TileLayout
end Ssc.D1


