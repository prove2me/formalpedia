-- Prove2me | Definitions.hex_b1.hex_0d.Def_SscRecursion
-- name    : SscRecursion
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:23.747788+00:00
-- url     : https://prove2.me/theorems/b10d4b52-767c-53c8-aac1-e5d5bb52db7e
-- title:
--   Recursive contraction and local matrix equations
-- statement:
--   A placement fixes the row expansion independently of vertex values. The recursive contraction interpolates weighted sums of smaller child graph evaluations and terminates by edge count.

import Definitions.hex_08.hex_9d.Def_SscRecursiveNetwork
import Definitions.hex_0e.hex_7a.Def_SscPlacement

namespace Ssc.D1

namespace TileLayout

variable {K R : Type} [Fintype K] [DecidableEq K] [CommRing R] {n a r : ℕ} (L : TileLayout K n a r)

/-- Local identities for one coefficient table at a fixed sample. They only refer to the packed
port matrix and to column vectors, independently of all vertex functions. -/
def RowExpansion (p : ℕ) (W : Fin n → Fin n → R) (Q : Fin n → L.Addresses → ℕ → R) : Prop :=
  (∀ e t, (L.place e).1≠t.1 ∨ L.rowSide e≠(L.endpoints t).1 ∨ L.rowSide e=(L.endpoints t).2 → ∀ b, Q e t b=0) ∧
  ∀ e (X : Fin n → R), ∑ j, W e j*X j =
    (∑ j, if L.rowSide e=L.colSide j then W e j*X j else 0) +
    ∑ t, (Finset.range p).sum (fun b => Q e t b*((2:R)^(b+1)*tileMoment L.place L.coord.val t b X))

/-- Select a coefficient table from the local equations for this matrix alone. -/
noncomputable def kernelTable (p : ℕ) (W : Fin n → Fin n → R) : Fin n → L.Addresses → ℕ → R := by
  classical
  exact if h : ∃ Q, L.RowExpansion p W Q then h.choose else 0

/-- Sum the weighted child results, visiting only affordable mode tuples. -/
noncomputable def foldChildren (p : ℕ) (child : Fin r → ModeCode (L.counts p) p → R) : R :=
  let modes := L.order p
  visitExponents (fun acc xs =>
    let β := readModeWord p modes xs
    acc+(2:R)^(codeWeight (fun g h z => L.tier g h z+1) β)*∏ g, child g β)
    (List.ofFn (fun i => L.tier (modes i).1 (modes i).2.1 (modes i).2.2)) (p-1) [] 0

end TileLayout

/-- A placement for an internal node. In particular, every permitted recursive call has
strictly fewer edges. No vertex values occur in the placement or in its obligations. -/
structure CallPlacement {A : Type} (G : PortNetwork A) where
  a : ℕ
  u : ℕ
  copies : ℕ
  degreeBound : ℕ
  valid : G.Valid degreeBound
  packetDegree : 2*2^a≤degreeBound
  positive : 0<u
  width : u≤G.edges
  digit : u≤a
  place : Fin G.edges → (Fin copies × Labels a 64) × Fin (2^a)
  injective : Function.Injective place
  leftGroup : Fin a → Fin G.left → Fin 64
  rightGroup : Fin a → Fin G.right → Fin 64
  leftPorts : ∀ (i : Fin a) v, ∀ e∈G.leftPort v, (tileGroups (fun k : Fin copies × Labels a 64 => k.2 i) (tileAt place i.val e)).1=leftGroup i v
  rightPorts : ∀ (i : Fin a) v, ∀ e∈G.rightPort v, (tileGroups (fun k : Fin copies × Labels a 64 => k.2 i) (tileAt place i.val e)).2=rightGroup i v
  shrink : ∀ (i : Fin a) g, let L : TileLayout (Fin copies × Labels a 64) G.edges a 64 := ⟨place,fun k => k.2 i,i⟩
    L.edgeCount g<G.edges

namespace CallPlacement

variable {f : Polynomial ℤ} {ell : ℕ} {G : PortNetwork (integralTower f ell)} (P : CallPlacement G)

abbrev layout (t : Grid P.a) (active : activeShift P.u t) :=
  nodeLayout P.place (fun i k => k.2 i) P.digit t active

/-- Calculate an internal sample from the answers to strictly smaller children. -/
noncomputable def sample (mon : f.Monic) (p : ℕ)
    (child : ∀ H : PortNetwork (integralTower f ell), H.edges<G.edges → (v : ℕ) → modularTower f ell v)
    (t : Grid P.a) (z : modularTower f ell (nodePrecision P.u G.edges p t)) : modularTower f ell (nodePrecision P.u G.edges p t) := by
  classical
  exact if act : activeShift P.u t then
    let L := P.layout t act
    let v := nodePrecision P.u G.edges p t
    let W := portWeight (scalarToSample f ell v) P.place t z
    let Q := L.kernelTable v W
    L.foldChildren v (fun g β =>
      let H := L.liftedChild G (freezeEntry mon ell v) W Q (P.leftGroup L.coord) (P.rightGroup L.coord)
        (P.leftPorts L.coord) (P.rightPorts L.coord) g β
      child H (P.shrink L.coord g) v)
  else 0

/-- Interpolate each sample and build the normal finite-ring representative from its coordinates. -/
noncomputable def recover (mon : f.Monic) (p : ℕ)
    (child : ∀ H : PortNetwork (integralTower f ell), H.edges<G.edges → (v : ℕ) → modularTower f ell v) : modularTower f ell p := by
  classical
  let words : Finset (Fin f.natDegree → Bool) := Finset.univ
  let values := fun t => sampleInterpolant words f ell (nodePrecision P.u G.edges p t) (P.sample mon p child t)
  exact coordinateValue (mon.map _) ell (fun j i => recoverResidues P.u G.edges p (centeredGridRep (packetCenter P.a))
    (readJetResidues P.u G.edges p ell mon values j i))

end CallPlacement

/-- Evaluate the entire recursion with placements chosen only from the current graph and
depth. The direct contraction is used at leaves and if the precision or interpolation grid
does not permit an internal call. The measure is the actual edge count. -/
noncomputable def evaluateTree {f : Polynomial ℤ} (mon : f.Monic) (ell : ℕ)
    (schedule : ℕ → (G : PortNetwork (integralTower f ell)) → Option (CallPlacement G))
    (depth : ℕ) (G : PortNetwork (integralTower f ell)) (p : ℕ) : modularTower f ell p :=
  match schedule depth G with
  | none => towerTransfer (residueHom p) f ell G.value
  | some P =>
    if 0<p ∧ G.edges*(2*2^P.a-1)<2^f.natDegree then
      P.recover mon p (fun H _ v => evaluateTree mon ell schedule (depth+1) H v)
    else towerTransfer (residueHom p) f ell G.value
termination_by G.edges

end Ssc.D1


