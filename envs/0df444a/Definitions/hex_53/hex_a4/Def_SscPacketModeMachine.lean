-- Prove2me | Definitions.hex_53.hex_a4.Def_SscPacketModeMachine
-- name    : SscPacketModeMachine
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:14:50.428548+00:00
-- url     : https://prove2.me/theorems/53a435cf-23ea-5a09-8bf6-41dd7a935b40
-- title:
--   Filtered mode traversal
-- statement:
--   Polynomial tape enumeration and exponent lookup for the two ordered lists of modes at a packet.

import Definitions.hex_c4.hex_b4.Def_SscModeCoordinates
import Definitions.hex_00.hex_17.Def_SscPacketWeightValues
import Definitions.hex_ac.hex_d6.Def_SscFilteredPorts

namespace Ssc.D1.PacketModeMachine

open WordCode WordFunction WordSelection NetworkOrder ModeCoordinates

def matchSide (outgoing : Bool) (a i g key p v : ℕ) :=
  let xy := TileCoordinates.sides key (v/p) a i
  decide ((if outgoing then xy.2 else xy.1)=g)

def list (outgoing : Bool) (a i g key span p : ℕ) := indices (span*p) (matchSide outgoing a i g key p)
def expAt (β : List Bool) (key span p v : ℕ) := (PackingPair.index (v+p*span*key) β).length

variable {n : ℕ} {x : Store n→List Bool} {a i g key span p v : Store n→ℕ}

def mask (outgoing : Bool) (A : Number a) (I : Number i) (G : Number g) (K : Number key) (P : Number p) (V : Number v) :
    Truth (fun s=>matchSide outgoing (a s) (i s) (g s) (key s) (p s) (v s)) := by
  cases outgoing
  · exact eqTest (TileCoordinates.rowWord K (quotient V P) A I) G
  · exact eqTest (TileCoordinates.colWord K (quotient V P) A I) G

def exponent (X : Routine x) (K : Number key) (D : Number span) (P : Number p) (V : Number v) :
    Number (fun s=>expAt (x s) (key s) (span s) (p s) (v s)) :=
  size (selectWord X (plus V (times (times P D) K)))

noncomputable def total (outgoing : Bool) (A : Number a) (I : Number i) (G : Number g) (K : Number key)
    (D : Number span) (P : Number p) : Number (fun s=>(list outgoing (a s) (i s) (g s) (key s) (span s) (p s)).length) :=
  let pred := mask outgoing (lift A) (lift I) (lift G) (lift K) (lift P) (size (argument 0))
  (WordSelection.count pred (times D P)).convert (fun s=>by simp only [list,Fin.cons_zero,Fin.tail_cons,lengthNat])

noncomputable def emit {f : Store (n+1)→List Bool} (outgoing : Bool) (A : Number a) (I : Number i) (G : Number g)
    (K : Number key) (D : Number span) (P : Number p) (F : Routine f) :
    Routine (fun s=>(list outgoing (a s) (i s) (g s) (key s) (span s) (p s)).flatMap (fun j=>f (Fin.cons (natWord j) s))) :=
  let pred := mask outgoing (lift A) (lift I) (lift G) (lift K) (lift P) (size (argument 0))
  (tabulate (whenTrue pred F (literal [])) (times D P)).convert (fun s=>by
    simp only [list,Fin.cons_zero,Fin.tail_cons,lengthNat,kept,indices])

theorem whereIndices {α : Type} (A : Numbered α) (P : α→Prop) [DecidablePred P]
    (p : ℕ→Bool) (same : ∀j : Fin A.size,p j.val=true ↔ P (A.decode j)) :
    (List.finRange (A.whereTrue P).size).map (fun j=>(A.decode.symm ((A.whereTrue P).decode j).val).val)=indices A.size p := by
  let F := (Finset.univ : Finset (Fin A.size)).filter (fun j=>P (A.decode j))
  have h := FilteredPorts.ordered F p (fun j=>by simpa [F] using same j)
  refine Eq.trans ?_ h
  apply List.map_congr_left
  intro j _
  exact congrArg Fin.val (A.decode.symm_apply_apply _)

variable {l r m a' H : ℕ} (place : Fin m→(Fin H×Labels a' 64)×Fin (2^a')) (i' : Fin a')
  (group : Fin 64) (k : Fin H×Labels a' 64) (prec : ℕ)

abbrev L := PacketWeights.layout place i'
def pairs := (fin (2^(i'.val+1))).pair (fin prec)

theorem test (outgoing : Bool) (j : Fin (pairs i' prec).size) :
    matchSide outgoing a' i'.val group.val (PlacementDigits.keyNumber k) prec j.val=true ↔
      side (L place i') outgoing k ((pairs i' prec).decode j)=group := by
  let z := (pairs i' prec).decode j
  have val : z.1.val=j.val/prec := rfl
  have ends := PacketWeights.endpoints k i' z.1
  change decide ((if outgoing then (TileCoordinates.sides (PlacementDigits.keyNumber k) (j.val/prec) a' i'.val).2
    else (TileCoordinates.sides (PlacementDigits.keyNumber k) (j.val/prec) a' i'.val).1)=group.val)=true ↔ _
  rw [←val,ends,decide_eq_true_eq]
  cases outgoing <;> exact Fin.val_inj

def localIndex (outgoing : Bool) (j : Fin (localOrder (L place i') outgoing prec group k).size) :=
  ((pairs i' prec).decode.symm (((localOrder (L place i') outgoing prec group k).decode j).val)).val

theorem order (outgoing : Bool) :
    (List.finRange (localOrder (L place i') outgoing prec group k).size).map (localIndex place i' group k prec outgoing)=
      list outgoing a' i'.val group.val (PlacementDigits.keyNumber k) (2^(i'.val+1)) prec :=
  whereIndices (pairs i' prec) (fun z=>side (L place i') outgoing k z=group) _ (test place i' group k prec outgoing)

abbrev Global := (L place i').Addresses×Fin prec

def exponentTape (β : Global place i' prec→Fin (prec+1)) :=
  packed (fun j=>natWord (β ((ModeCoordinates.all H a' i'.val prec).decode j)).val)

theorem read (β : Global place i' prec→Fin (prec+1)) (slot : Fin (2^(i'.val+1))) (tier : Fin prec) :
    expAt (exponentTape place i' prec β) (PlacementDigits.keyNumber k) (2^(i'.val+1)) prec
      (((pairs i' prec).decode.symm (slot,tier)).val)=(β ((k,slot),tier)).val := by
  let all := ModeCoordinates.all H a' i'.val prec
  let addr := all.decode.symm ((k,slot),tier)
  have idx : ((pairs i' prec).decode.symm (slot,tier)).val+prec*2^(i'.val+1)*PlacementDigits.keyNumber k=addr.val := by
    rw [show addr.val=ModeCoordinates.rank (PlacementDigits.keyNumber k) slot.val tier.val i'.val prec from ModeCoordinates.numeric ..]
    change tier.val+prec*slot.val+prec*2^(i'.val+1)*_=tier.val+prec*(slot.val+2^(i'.val+1)*_)
    ring
  rw [expAt,idx,exponentTape,show PackingPair.index addr.val (packed (fun j=>natWord (β (all.decode j)).val))=
      natWord (β (all.decode addr)).val from PackingScore.atIndex _ addr,lengthNat,Equiv.apply_symm_apply]

end Ssc.D1.PacketModeMachine


