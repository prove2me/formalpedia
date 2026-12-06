-- Prove2me | Definitions.hex_f0.hex_22.Def_SscChildPorts
-- name    : SscChildPorts
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:57:04.8404+00:00
-- url     : https://prove2.me/theorems/f022da5e-f704-5ab4-bfb4-83b850d49f44
-- title:
--   Numbered child edges and transported port lists
-- statement:
--   Each real row or column port of a group becomes one new edge. The two ordered parent sides, the packet position and side of each edge, and the assignment bijection are specified explicitly.

import Definitions.hex_59.hex_ee.Def_SscPackedSample

namespace Ssc.D1.TileLayout

variable {K : Type} {n a r : ℕ} (L : TileLayout K n a r) (g : Fin r)

def edgeCount := (portsIn L.rowSide g).card+(portsIn L.colSide g).card

def numberedPorts : Fin (L.edgeCount g) ≃ ({e : Fin n // L.rowSide e=g} ⊕ {e : Fin n // L.colSide e=g}) :=
  finSumFinEquiv.symm.trans ((portNumber L.rowSide g).sumCongr (portNumber L.colSide g))

/-- Row and column ports of the same parent wire are separate edges of its group child. -/
def childSlot (j : Fin (L.edgeCount g)) : K × (Fin (2^a) ⊕ Fin (2^a)) :=
  match L.numberedPorts g j with
  | .inl e => ((L.place e.val).1,.inl (L.place e.val).2)
  | .inr e => ((L.place e.val).1,.inr (L.place e.val).2)

def childBits : (Fin (L.edgeCount g) → Bool) ≃ Fin (localSize L.rowSide L.colSide g) :=
  ((Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ Bool)).trans (groupBits L.rowSide L.colSide g).symm

/-- Transport an original ordered vertex port list to the corresponding side of the child's edge list. -/
def rowPortList (l : List (Fin n)) (ok : ∀ e∈l, L.rowSide e=g) : List (Fin (L.edgeCount g)) :=
  l.attach.map (fun e => (L.numberedPorts g).symm (.inl ⟨e.val,ok e.val e.property⟩))

def colPortList (l : List (Fin n)) (ok : ∀ e∈l, L.colSide e=g) : List (Fin (L.edgeCount g)) :=
  l.attach.map (fun e => (L.numberedPorts g).symm (.inr ⟨e.val,ok e.val e.property⟩))

def packetPortList [DecidableEq K] (k : K) : List (Fin (L.edgeCount g)) :=
  (List.finRange (L.edgeCount g)).filter (fun j => decide ((L.childSlot g j).1=k))

end Ssc.D1.TileLayout


