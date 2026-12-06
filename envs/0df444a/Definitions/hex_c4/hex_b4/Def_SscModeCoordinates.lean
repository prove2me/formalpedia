-- Prove2me | Definitions.hex_c4.hex_b4.Def_SscModeCoordinates
-- name    : SscModeCoordinates
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:17.071173+00:00
-- url     : https://prove2.me/theorems/c4b4e136-de4c-534f-ae71-7a1bb7f41a52
-- title:
--   Numerical local mode addresses
-- statement:
--   Incoming and outgoing packet modes are indexed by their slot and tier, with an explicit rank in the global exponent array.

import Definitions.hex_3a.hex_31.Def_SscPacketNumbering
import Definitions.hex_60.hex_32.Def_SscNetworkOrder
import Definitions.hex_82.hex_3d.Def_SscPlacementDigits

namespace Ssc.D1.ModeCoordinates

open NetworkOrder

variable {K : Type} [Fintype K] [DecidableEq K] {n a r : ℕ}

def swapped {Z : Type} {m : ℕ} (ends : Z→Fin m×Fin m) (g h : Fin m) :
    ModeFiber ends h g ≃ {z : {u : Z // (ends u).2=g} // (ends z.val).1=h} where
  toFun u := ⟨⟨u.val.val,u.property⟩,u.val.property⟩
  invFun u := ⟨⟨u.val.val,u.property⟩,u.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def outgoingAt {Z : Type} [Fintype Z] {m} (ends : Z→Fin m×Fin m) (g : Fin m) :
    (Σ h,Fin (modeCounts ends h g)) ≃ {u : Z // (ends u).2=g} :=
  (Equiv.sigmaCongrRight (fun h=>(Fintype.equivFin (ModeFiber ends h g)).symm.trans (swapped ends g h))).trans
    (Equiv.sigmaFiberEquiv (fun u : {u : Z // (ends u).2=g}=>(ends u.val).1))

variable (L : TileLayout K n a r)

abbrev coord (p : ℕ) := Fin (2^(L.coord.val+1))×Fin p

def side (outgoing : Bool) (key : K) {p : ℕ} (z : coord L p) :=
  let g := L.endpoints (key,z.1)
  if outgoing then g.2 else g.1

abbrev Local (outgoing : Bool) (p : ℕ) (g : Fin r) (key : K) := {z : coord L p // side L outgoing key z=g}

private def keepKey {p} (outgoing : Bool) (g : Fin r) (key : K) :
    {t : {u : L.Addresses×Fin p // (if outgoing then (L.endpoints u.1).2 else (L.endpoints u.1).1)=g} // t.val.1.1=key} ≃
      Local L outgoing p g key where
  toFun t := ⟨(t.val.val.1.2,t.val.val.2),by have h := t.val.property; obtain ⟨⟨⟨⟨j,s⟩,b⟩,hp⟩,rfl⟩ := t; exact hp⟩
  invFun t := ⟨⟨((key,t.val.1),t.val.2),t.property⟩,rfl⟩
  left_inv t := by obtain ⟨⟨⟨⟨j,s⟩,b⟩,h⟩,rfl⟩ := t; rfl
  right_inv _ := rfl

noncomputable def inputs (p : ℕ) (g : Fin r) (k : K) : L.PacketIncoming p g k ≃ Local L false p g k :=
  (Equiv.subtypeEquiv (incomingAt (L.modeEnds p) g) (fun _=>Iff.rfl)).trans (keepKey L false g k)

noncomputable def outputs (p : ℕ) (g : Fin r) (k : K) : L.PacketOutgoing p g k ≃ Local L true p g k :=
  (Equiv.subtypeEquiv (outgoingAt (L.modeEnds p) g) (fun _=>Iff.rfl)).trans (keepKey L true g k)

theorem readIn {p g k} (v : L.PacketIncoming p g k) :
    let u := ((inputs L p g k) v).val
    L.address g v.val.1 v.val.2=((k,u.1),u.2) := by
  have eq : (L.address g v.val.1 v.val.2).1.1=k := v.property
  apply Prod.ext
  · exact Prod.ext eq rfl
  · rfl

theorem readOut {p g k} (v : L.PacketOutgoing p g k) :
    let u := ((outputs L p g k) v).val
    L.address v.val.1 g v.val.2=((k,u.1),u.2) := by
  have eq : (L.address v.val.1 g v.val.2).1.1=k := v.property
  apply Prod.ext
  · exact Prod.ext eq rfl
  · rfl

def localOrder (outgoing : Bool) (p : ℕ) (g : Fin r) (key : K) : Numbered (Local L outgoing p g key) :=
  ((fin (2^(L.coord.val+1))).pair (fin p)).whereTrue (fun z=>side L outgoing key z=g)

noncomputable def orderedIn (p : ℕ) (g : Fin r) (key : K) :=
  (localOrder L false p g key).decode.trans (inputs L p g key).symm

noncomputable def orderedOut (p : ℕ) (g : Fin r) (key : K) :=
  (localOrder L true p g key).decode.trans (outputs L p g key).symm

noncomputable def code {p} (exponent : L.Addresses×Fin p→Fin (p+1)) : ModeCode (L.counts p) p :=
  fun g m=>exponent (L.address g m.1 m.2)

def all (H a i p : ℕ) := ((keys H a 64).pair (fin (2^(i+1)))).pair (fin p)

def rank (key slot tier phase p : ℕ) := tier+p*(slot+2^(phase+1)*key)

theorem numeric {H a i p} (key : Fin H×Labels a 64) (s : Fin (2^(i+1))) (b : Fin p) :
    ((all H a i p).decode.symm ((key,s),b)).val=rank (PlacementDigits.keyNumber key) s.val b.val i p := rfl

end Ssc.D1.ModeCoordinates


