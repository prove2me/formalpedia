-- Prove2me | Definitions.hex_0e.hex_7a.Def_SscPlacement
-- name    : SscPlacement
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:21.366669+00:00
-- url     : https://prove2.me/theorems/0e7a69dc-4b9c-5e61-b561-a6da6f8a3d22
-- title:
--   Indexed edge placement and base-r label digits
-- statement:
--   A color class is ordered by the graph's edge indices. The rank of an edge gives its copy block and binary word. The reversible packet map assigns a common position to its endpoints.

import Definitions.hex_a3.hex_c3.Def_SscSlots
import Definitions.hex_29.hex_28.Def_SscPacking
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort

namespace Ssc.D1

/-- Expand the two numerical vertex labels to their base-r digits, in coordinate order. -/
def labelDigits {a r : ℕ} : (Fin (r^a) × Fin (r^a)) ≃ Labels a r where
  toFun z := fun i => (finFunctionFinEquiv.symm z.1 i, finFunctionFinEquiv.symm z.2 i)
  invFun f := (finFunctionFinEquiv (fun i => (f i).1), finFunctionFinEquiv (fun i => (f i).2))
  left_inv := by rintro ⟨x,y⟩; simp
  right_inv := by intro f; funext i; simp

/-- Decode a slot number into its constituent bits, least significant coordinate first. -/
def slotDigits {a : ℕ} : Fin (2^a) ≃ SlotBits a :=
  finFunctionFinEquiv.symm.trans (Equiv.arrowCongr (Equiv.refl (Fin a)) finTwoEquiv)

def indexInClass {M a r : ℕ} (colors : Fin M → Labels a r) (e : Fin M) :
    Fin (Finset.univ.filter (fun i => colors i=colors e)).card :=
  let members := Finset.univ.filter (fun i => colors i=colors e)
  (members.orderIsoOfFin rfl).symm ⟨e,by simp [members]⟩

def copyIndex {M a r H : ℕ} (colors : Fin M → Labels a r)
    (capacity : ∀ label, (Finset.univ.filter (fun e => colors e=label)).card ≤ H*2^a)
    (e : Fin M) : Fin H × Fin (2^a) :=
  finProdFinEquiv.symm (Fin.castLE (capacity _) (indexInClass colors e))

/-- Place an indexed real edge, assigning the same slot to both of its endpoints. -/
def placeEdge {M a r H : ℕ} (colors : Fin M → Labels a r)
    (capacity : ∀ label, (Finset.univ.filter (fun e => colors e=label)).card ≤ H*2^a)
    (e : Fin M) : (Fin H × Labels a r) × SlotBits a :=
  let copy := copyIndex colors capacity e
  packetSlots ((copy.1,colors e),slotDigits copy.2)

def packingLabels {l r M : ℕ} (ends : Fin M → Fin l × Fin r) (a colors : ℕ)
    (positive : 0 < colors) (e : Fin M) : Labels a colors :=
  labelDigits (edgeColor ends (greedyColoring ends (colors^a) (Nat.pow_pos positive)) e)

end Ssc.D1


