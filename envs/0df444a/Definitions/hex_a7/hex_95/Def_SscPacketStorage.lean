-- Prove2me | Definitions.hex_a7.hex_95.Def_SscPacketStorage
-- name    : SscPacketStorage
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:45.118107+00:00
-- url     : https://prove2.me/theorems/a795ca67-8b81-57df-adf2-40e182d5ab01
-- title:
--   Build immutable descriptions from the creation-time graph
-- statement:
--   Flags, bit indices, incoming coefficients and outgoing linear forms are collected into finite rows while the graph placement and its creation precision are available.

import Definitions.hex_f9.hex_a1.Def_SscPacketTable

namespace Ssc.D1.TileLayout

variable {K X : Type} [Fintype K] [DecidableEq K] {n a r : ℕ} (L : TileLayout K n a r)

abbrev PacketIncoming (p : ℕ) (g : Fin r) (k : K) := {m : Incoming (L.counts p) g // L.targetPacket g m=k}
abbrev PacketOutgoing (p : ℕ) (g : Fin r) (k : K) := {m : L.Outgoing p g // L.sourcePacket g m=k}

/-- Translate parent column addresses into positions of the packet's local bit string.
An out-of-group column contributes the zero entry. -/
def portForm (ops : RingCode X) (g : Fin r) (k : K) (coefficient : Fin n → X) : PortForm X :=
  (List.finRange n).map (fun j => if h : L.colSide j=g then
    ((L.packetPortList g k).idxOf ((L.numberedPorts g).symm (.inr ⟨j,h⟩)),coefficient j)
    else (0,ops.zero))

def selectorIndex (g : Fin r) (k : K) (j : Fin (portsIn L.rowSide g).card) : ℕ :=
  (L.packetPortList g k).idxOf (finSumFinEquiv (.inl j : Fin (portsIn L.rowSide g).card ⊕ Fin (portsIn L.colSide g).card))

/-- Store the coefficients of one selected affine row. -/
noncomputable def storeRow {p m : ℕ} (ops : RingCode X) (W : Fin n→Fin n→X) (Q : Fin n→L.Addresses→ℕ→X)
    (g : Fin r) (k : K) (ins : Fin m ≃ L.PacketIncoming p g k) (j : Fin (portsIn L.rowSide g).card) : PacketRow X m :=
  let e := groupedPosition L.rowSide ⟨g,j⟩
  {selectorPort := L.selectorIndex g k j, columns := L.portForm ops g k (W e),
   modes := Vector.ofFn (fun i =>
     let v := (ins i).val
     let addr := L.address g v.1 v.2
     Q e addr.1 addr.2.val)}

/-- Store one source power as a fixed exponent and an indexed local linear form. -/
noncomputable def storeSource {p : ℕ} (ops : RingCode X) (scalar : ℕ→X) (g : Fin r) (k : K)
    (β : ModeCode (L.counts p) p) (m : L.PacketOutgoing p g k) : ℕ × PortForm X :=
  let v := m.val
  let addr := L.address v.1 g v.2
  let z := fun j => if j∈tileEdges L.place L.coord.val addr.1 then
    scalar (((L.place j).2.val/2^(L.coord.val+1))^addr.2.val) else ops.zero
  ((β v.1 ⟨g,v.2⟩).val,L.portForm ops g k z)

/-- Capture the packet's coefficients once at its creation precision, independently of
future port arguments. Incoming and outgoing modes may use any fixed finite numberings. -/
noncomputable def storePacket {p m s : ℕ} (ops : RingCode X) (scalar : ℕ→X)
    (W : Fin n→Fin n→X) (Q : Fin n→L.Addresses→ℕ→X) (g : Fin r) (k : K)
    (β : ModeCode (L.counts p) p) (ins : Fin m ≃ L.PacketIncoming p g k) (outs : Fin s ≃ L.PacketOutgoing p g k) :
    PacketTable X m :=
  let selected := (List.finRange (portsIn L.rowSide g).card).filter (fun j => decide (L.rowPacket g j=k))
  ⟨Vector.ofFn (fun i => (β g (ins i).val).val),selected.map (L.storeRow ops W Q g k ins),
    (List.finRange s).map (fun j => L.storeSource ops scalar g k β (outs j))⟩

end Ssc.D1.TileLayout


