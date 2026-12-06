-- Prove2me | Definitions.hex_c6.hex_f2.Def_SscGroupAssignments
-- name    : SscGroupAssignments
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:35.910652+00:00
-- url     : https://prove2.me/theorems/c6f2555c-8ffc-52b7-8bff-6e0628307607
-- title:
--   Bit assignments and vertex products of groups of ports
-- statement:
--   Explicitly group each indexed real port by its owner's label, pack both sets of local bits into a binary index, and evaluate the product of retained vertex entries from these bits alone.

import Definitions.hex_0e.hex_7a.Def_SscPlacement
import Mathlib.Logic.Equiv.Sum

namespace Ssc.D1

def portsIn {n r : ℕ} (side : Fin n → Fin r) (g : Fin r) : Finset (Fin n) :=
  Finset.univ.filter (fun i => side i=g)

def portNumber {n r : ℕ} (side : Fin n → Fin r) (g : Fin r) :
    Fin (portsIn side g).card ≃ {i : Fin n // side i=g} :=
  ((portsIn side g).orderIsoOfFin rfl).toEquiv.trans
    (Equiv.subtypeEquivRight (fun _ => by simp [portsIn]))

def groupedPosition {n r : ℕ} (side : Fin n → Fin r) :
    (Σ g, Fin (portsIn side g).card) ≃ Fin n :=
  (Equiv.sigmaCongrRight (portNumber side)).trans (Equiv.sigmaFiberEquiv side)

def readGroups {n r : ℕ} (side : Fin n → Fin r) :
    (Fin n → Bool) ≃ (∀ g, Fin (portsIn side g).card → Bool) :=
  (Equiv.arrowCongr (groupedPosition side).symm (Equiv.refl Bool)).trans (Equiv.piCurry (fun _ _ => Bool))

def localSize {n r : ℕ} (rows cols : Fin n → Fin r) (g : Fin r) : ℕ :=
  2^(portsIn rows g).card * 2^(portsIn cols g).card

def groupBits {n r : ℕ} (rows cols : Fin n → Fin r) (g : Fin r) :
    Fin (localSize rows cols g) ≃ ((Fin (portsIn rows g).card → Bool) × (Fin (portsIn cols g).card → Bool)) :=
  finProdFinEquiv.symm.trans (slotDigits.prodCongr slotDigits)

/-- A pair consists of the column assignment followed by the row assignment, as in deformation.
The row and column ports of each group are numbered in their original edge-index order. -/
def packAssignment {n r : ℕ} (rows cols : Fin n → Fin r) :
    ((Fin n → Bool) × (Fin n → Bool)) ≃ (∀ g, Fin (localSize rows cols g)) where
  toFun xy := fun g => (groupBits rows cols g).symm (readGroups rows xy.2 g,readGroups cols xy.1 g)
  invFun codes := ((readGroups cols).symm (fun g => (groupBits rows cols g (codes g)).2),
    (readGroups rows).symm (fun g => (groupBits rows cols g (codes g)).1))
  left_inv := by rintro ⟨x,y⟩; simp
  right_inv := by intro codes; funext g; simp

/-- Extend the bits of one group to a global assignment. Vertices of that group only query
bits of their own ports, so the fixed value outside the group does not enter their entries. -/
def localBits {n r : ℕ} (side : Fin n → Fin r) (g : Fin r) (bits : Fin (portsIn side g).card → Bool) (e : Fin n) : Bool :=
  if h : side e=g then bits ((portNumber side g).symm ⟨e,h⟩) else false

def vertexProduct {R : Type} [CommMonoid R] {n V : ℕ} (ports : Fin V → List (Fin n))
    (entry : Fin V → List Bool → R) (x : Fin n → Bool) : R :=
  ∏ v, entry v ((ports v).map x)

def localVertexProduct {R : Type} [CommMonoid R] {n r V : ℕ} (side : Fin n → Fin r) (label : Fin V → Fin r)
    (ports : Fin V → List (Fin n)) (entry : Fin V → List Bool → R) (g : Fin r)
    (bits : Fin (portsIn side g).card → Bool) : R :=
  (Finset.univ.filter (fun v => label v=g)).prod (fun v => entry v ((ports v).map (localBits side g bits)))

def retainedEntry {R : Type} [CommMonoid R] {n r l h : ℕ} (rows cols : Fin n → Fin r)
    (lv : Fin l → Fin r) (rv : Fin h → Fin r) (lp : Fin l → List (Fin n)) (rp : Fin h → List (Fin n))
    (le : Fin l → List Bool → R) (re : Fin h → List Bool → R) (g : Fin r) (code : Fin (localSize rows cols g)) : R :=
  let xy := groupBits rows cols g code
  localVertexProduct rows lv lp le g xy.1 * localVertexProduct cols rv rp re g xy.2

def groupedRead {n r : ℕ} (rows cols : Fin n → Fin r) (g : Fin r) (h : Fin (portsIn rows g).card)
    (code : Fin (localSize rows cols g)) : Bool := (groupBits rows cols g code).1 h

end Ssc.D1


