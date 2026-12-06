-- Prove2me | Definitions.hex_72.hex_8b.Def_SscPacketEvaluation
-- name    : SscPacketEvaluation
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:57:29.702977+00:00
-- url     : https://prove2.me/theorems/728b95bb-5294-56e8-8af8-096df1c4ccfa
-- title:
--   Evaluating a packet tensor from its ordered arguments
-- statement:
--   The packet rows read the local assignment and the variables addressed to that packet. The requested coefficient and powers of source moments define the packet entry.

import Definitions.hex_f0.hex_22.Def_SscChildPorts
import Definitions.hex_88.hex_f0.Def_SscPacketEntry

namespace Ssc.D1.TileLayout

variable {K : Type} {n a r : ℕ} (L : TileLayout K n a r) [Fintype K] [DecidableEq K]

def rowPacket (g : Fin r) (j : Fin (portsIn L.rowSide g).card) : K :=
  (L.place (groupedPosition L.rowSide ⟨g,j⟩)).1

noncomputable def targetPacket {p : ℕ} (g : Fin r) (v : Incoming (L.counts p) g) : K :=
  (L.address g v.1 v.2).1.1

abbrev Outgoing (p : ℕ) (g : Fin r) := Σ t : Fin r, Fin (L.counts p t g)

noncomputable def sourcePacket {p : ℕ} (g : Fin r) (v : L.Outgoing p g) : K := (L.address v.1 g v.2).1.1

/-- Extend a packet's ordered arguments by zero on edges of all other packets. -/
def packetWord (g : Fin r) (k : K) (bits : List Bool) (j : Fin (L.edgeCount g)) : Bool :=
  bits[(L.packetPortList g k).idxOf j]?.getD false

def packetCode (g : Fin r) (k : K) (bits : List Bool) : Fin (localSize L.rowSide L.colSide g) :=
  L.childBits g (L.packetWord g k bits)

variable {R : Type} [CommRing R]

/-- The affine pair represents z or 1-z according to the retained row bit. -/
noncomputable def packetAffine {p : ℕ} (W : Fin n → Fin n → R) (Q : Fin n → L.Addresses → ℕ → R)
    (g : Fin r) (k : K) (v : Fin (localSize L.rowSide L.colSide g)) (j : Fin (portsIn L.rowSide g).card) :
    R × ({m : Incoming (L.counts p) g // L.targetPacket g m=k} → R) :=
  let read := groupedRead L.rowSide L.colSide g j v
  let c := L.localTerm W g j v
  let q := L.coefficients (p:=p) Q g j
  (selector read c,fun m => if read then q m.val else -q m.val)

noncomputable def packetRows (p : ℕ) (W : Fin n → Fin n → R) (Q : Fin n → L.Addresses → ℕ → R)
    (g : Fin r) (k : K) (v : Fin (localSize L.rowSide L.colSide g)) :=
  ((List.finRange (portsIn L.rowSide g).card).filter (fun j => decide (L.rowPacket g j=k))).map
    (L.packetAffine (p:=p) W Q g k v)

noncomputable def sourcePower {p : ℕ} (g : Fin r) (β : ModeCode (L.counts p) p)
    (v : Fin (localSize L.rowSide L.colSide g)) (m : L.Outgoing p g) : R :=
  L.sources (R:=R) p m.1 g m.2 v ^ (β m.1 ⟨g,m.2⟩).val

noncomputable def packetScalar {p : ℕ} (W : Fin n → Fin n → R) (Q : Fin n → L.Addresses → ℕ → R)
    (g : Fin r) (β : ModeCode (L.counts p) p) (k : K) (v : Fin (localSize L.rowSide L.colSide g)) : R :=
  packetCoeff (L.packetRows p W Q g k v) (fun m => (β g m.val).val) *
    (Finset.univ.filter (fun m : L.Outgoing p g => L.sourcePacket g m=k)).prod (L.sourcePower g β v)

end Ssc.D1.TileLayout


