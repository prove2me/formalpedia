-- Prove2me | Definitions.hex_bf.hex_e2.Def_SscPacketPortMachine
-- name    : SscPacketPortMachine
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:19:10.053023+00:00
-- url     : https://prove2.me/theorems/bfe274c8-9f25-5d56-89be-79243dcec0d9
-- title:
--   Port indices inside a packet
-- statement:
--   A tape routine for the local index of a parent row or column, including the conventional default for an absent port.

import Definitions.hex_12.hex_d2.Def_SscChildRows
import Definitions.hex_a7.hex_95.Def_SscPacketStorage

namespace Ssc.D1.PacketPortMachine

open WordCode WordFunction WordSelection ChildFrame ChildMembership ChildGeometry

def position (n j : ℕ) (p : ℕ→Bool) :=
  if j<n ∧ p j then (indices j p).length else (indices n p).length

theorem indexOf (n j : ℕ) (p : ℕ→Bool) : (indices n p).idxOf j=position n j p := by
  by_cases h : j<n ∧ p j
  · rw [position,if_pos h]
    obtain ⟨t,eq⟩ := Nat.exists_eq_add_of_le (show j+1≤n from h.1)
    subst n
    have absent : j∉indices j p := by simp [indices]
    induction t with
    | zero =>
      simp only [Nat.add_zero]
      rw [indices,List.range_succ,List.filter_append,List.filter_cons_of_pos h.2,List.filter_nil,
        List.idxOf_append_of_notMem (show j∉(List.range j).filter p from absent)]
      simp [indices]
    | succ t ih =>
      rw [Nat.add_succ,indices,List.range_succ,List.filter_append,List.idxOf_append_of_mem]
      · exact ih ⟨by omega,h.2⟩ 
      · simp [h.2]; omega
  · have no : j∉indices n p := by simpa [indices] using h
    rw [position,if_neg h,List.idxOf_of_notMem no]

theorem finIndex {m : ℕ} (xs : List (Fin m)) (j : Fin m) : (xs.map Fin.val).idxOf j.val=xs.idxOf j := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x=j
    · subst x; simp
    · have diff : x.val≠j.val := fun eq=>h (Fin.ext eq)
      simpa only [List.map_cons,List.idxOf_cons_ne _ diff,List.idxOf_cons_ne _ h] using congrArg Nat.succ ih

def port (col : Bool) (raw : List Bool) (a i g n k e : ℕ) :=
  position (childCount raw a i g n) (childId col raw a i g n e) (inPacket raw a i g n k)

variable {b : ℕ} {x : Store b→List Bool} {a i g n k e : Store b→ℕ}

noncomputable def rankWord (col : Bool) (X : Routine x) (A : Number a) (I : Number i) (G : Number g)
    (N : Number n) (K : Number k) (E : Number e) :
    Number (fun s=>port col (x s) (a s) (i s) (g s) (n s) (k s) (e s)) := by
  let sz := sizeOfChild X A I G N
  let addr := newId col X A I G N E
  let pred := wireIn (lift X) (lift A) (lift I) (lift G) (lift N) (lift K) (size (argument 0))
  let partialCount := WordSelection.count pred addr
  let allCount := WordSelection.count pred sz
  let hit := whenTrue (wireIn X A I G N K addr) partialCount allCount
  apply (whenTrue (PlacementArithmetic.ltTest addr sz) hit allCount).convert
  intro s
  simp only [Fin.tail_cons,Fin.cons_zero,lengthNat,port,position,decide_eq_true_eq,ite_and,apply_ite natWord]

variable {l r m a' : ℕ} (B : Group l r m a') (key : Group.Key (e:=m) (a:=a'))

theorem result (col : Bool) (e : Fin m) (j : Fin (B.layout.edgeCount B.target))
    (eq : childId col B.tape a' B.coord.val B.target.val m e.val=j.val) :
    port col B.tape a' B.coord.val B.target.val m (PlacementDigits.keyNumber key) e.val=
      (B.layout.packetPortList B.target key).idxOf j := by
  rw [port,B.edgeCount,eq,←indexOf,ChildRows.packetIndices,finIndex]

theorem column (e : Fin m) (ok : B.layout.colSide e=B.target) :
    port true B.tape a' B.coord.val B.target.val m (PlacementDigits.keyNumber key) e.val=
      (B.layout.packetPortList B.target key).idxOf ((B.layout.numberedPorts B.target).symm (.inr ⟨e,ok⟩)) :=
  result B key true e _ (B.colId e ok)

theorem selector (j : Fin (portsIn B.layout.rowSide B.target).card) :
    port false B.tape a' B.coord.val B.target.val m (PlacementDigits.keyNumber key)
      (groupedPosition B.layout.rowSide ⟨B.target,j⟩).val=B.layout.selectorIndex B.target key j := by
  let q := portNumber B.layout.rowSide B.target j
  let eq := B.rowId q.val q.property
  change _=(B.layout.packetPortList B.target key).idxOf (finSumFinEquiv (.inl j))
  apply result B key false q.val
  have same := (portNumber B.layout.rowSide B.target).symm_apply_apply j
  change _=(finSumFinEquiv (.inl j : Fin (portsIn B.layout.rowSide B.target).card ⊕ Fin (portsIn B.layout.colSide B.target).card)).val
  rw [eq]
  change (finSumFinEquiv (.inl ((portNumber B.layout.rowSide B.target).symm q) : Fin (portsIn B.layout.rowSide B.target).card ⊕ _)).val=_
  rw [show (portNumber B.layout.rowSide B.target).symm q=j from same]

end Ssc.D1.PacketPortMachine


