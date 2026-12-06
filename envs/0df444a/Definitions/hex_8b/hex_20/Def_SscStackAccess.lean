-- Prove2me | Definitions.hex_8b.hex_20.Def_SscStackAccess
-- name    : SscStackAccess
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:22.974639+00:00
-- url     : https://prove2.me/theorems/8b201cc1-59fc-5151-9c7d-143fb3dab307
-- title:
--   Stack lookup and removal on the physical tape
-- statement:
--   Actual TM0 transitions traverse whole stacks, locate the addressed row and shift the suffix left after a pop.

import Definitions.hex_ae.hex_90.Def_SscStackMovement

namespace Ssc.StackCode.Physical

variable {k : ℕ} {Q : Type} (P : Program k Q) (N : Numbering k Q)

private theorem trim (s : Label k Q) (L : List Symbol) (p : ℤ) :
    cfg N s L [.blank] p=cfg N s L [] p := by
  have pad : Turing.ListBlank.mk ([] : List Symbol) = Turing.ListBlank.mk [.blank] := by
    apply Quotient.sound'
    exact Or.inl ⟨1,rfl⟩
  unfold cfg Turing.Tape.mk₂
  rw [←pad]

theorem popLoop (q : Q) (cap : ℕ) (hole : Symbol) (L R : List Symbol)
    (lc : Symbol.blank∉L) (rc : Symbol.blank∉R) (bound : L.length+R.length+1≤cap) :
    Segment (machine P N) (-1) cap (cfg N (.readNext q) (hole::L) R (L.length+1))
      (L.length+5*R.length+4) (cfg N (.run q) [] (L.reverse++R) 0) := by
  induction R generalizing L hole with
  | nil =>
    have b0 : (-1:ℤ)≤L.length ∧ (L.length:ℤ)≤cap := by simp at bound; omega
    have b1 : (-1:ℤ)≤(L.length:ℤ)+1 ∧ (L.length:ℤ)+1≤cap := by simp at bound; omega
    have a := left P N (.readNext q) (.writePrevious .blank q) hole L [] (L.length+1) rfl
    have b := write P N (.writePrevious .blank q) (.stepBack q) .blank L [hole] L.length rfl
    have c := returnAt P N q cap L [] lc (by simp at bound; omega)
    rw [show [hole].tail = ([] : List Symbol) by rfl,trim N] at b
    simp only [add_sub_cancel_right] at a
    simpa using Segment.cons b1 a (Segment.cons b0 b c)
  | cons x xs ih =>
    have hx : x≠.blank := fun e => rc (e ▸ List.mem_cons_self)
    have hc : Symbol.blank∉xs := fun h => rc (List.mem_cons_of_mem _ h)
    have lcx : Symbol.blank∉x::L := by simp [Ne.symm hx,lc]
    have hcap : L.length+xs.length+2≤cap := by simp at bound; omega
    have b0 : (-1:ℤ)≤L.length ∧ (L.length:ℤ)≤cap := by omega
    have b1 : (-1:ℤ)≤(L.length:ℤ)+1 ∧ (L.length:ℤ)+1≤cap := by omega
    have a := left P N (.readNext q) (.writePrevious x q) hole L (x::xs) (L.length+1) rfl
    have b := write P N (.writePrevious x q) (.toSource q) x L (hole::x::xs) L.length
      (by simp [transition,hx])
    have c := right P N (.toSource q) (.advanceSource q) x L (x::xs) L.length rfl
    have d := right P N (.advanceSource q) (.readNext q) x (x::L) xs (L.length+1) rfl
    have e := ih x (x::L) lcx hc (by simp; omega)
    simp only [add_sub_cancel_right] at a
    have path := Segment.cons b1 a (Segment.cons b0 b (Segment.cons b0 c (Segment.cons b1 d (by simpa using e))))
    convert path using 1 <;> simp <;> omega

theorem bitsClean (w : List Bool) : Symbol.blank ∉ w.map bit := by
  simp only [List.mem_map]
  rintro ⟨b,_,h⟩
  cases b <;> cases h

theorem rowsClean (w : List (List Bool)) : Symbol.blank ∉ packRows w := by
  induction w with
  | nil => simp [packRows]
  | cons v vs ih => simpa [packRows,List.append_assoc] using And.intro (bitsClean v) ih

theorem skipBits (j : Fin (k+1)) (op : Op Q) (w : List Bool) (L R : List Symbol)
    (cap : ℕ) (hj : j.val ≠ 0) (bound : L.length+w.length≤cap) :
    Segment (machine P N) (-1) cap (cfg N (.seek j op) L (w.map bit ++ R) L.length)
      w.length (cfg N (.seek j op) ((w.map bit).reverse++L) R ((L.length:ℤ)+w.length)) := by
  induction w generalizing L with
  | nil =>
    simpa using Segment.stop (M:=machine P N) (cfg N (.seek j op) L R L.length)
      (show (-1:ℤ)≤L.length ∧ (L.length:ℤ)≤cap by simp at bound; omega)
  | cons b w ih =>
    have bnd : (-1:ℤ)≤L.length ∧ (L.length:ℤ)≤cap := by simp at bound; omega
    have a := right P N (.seek j op) (.seek j op) (bit b) L (w.map bit++ R) L.length
      (by cases b <;> simp [transition,hj,bit])
    have c := ih (bit b::L) (by simp at bound ⊢; omega)
    have path := Segment.cons bnd a (by simpa using c)
    simpa [List.reverse_cons,List.append_assoc,Int.add_assoc,Int.add_comm,Int.add_left_comm] using path

theorem skipRows (j : Fin (k+1)) (op : Op Q) (pre : List (List Bool)) (L R : List Symbol)
    (cap : ℕ) (hj : j.val=pre.length) (bound : L.length+(packRows pre).length≤cap) :
    Segment (machine P N) (-1) cap (cfg N (.seek j op) L (packRows pre ++ R) L.length)
      (packRows pre).length (cfg N (.seek 0 op) ((packRows pre).reverse++L) R ((L.length:ℤ)+(packRows pre).length)) := by
  induction pre generalizing L j with
  | nil =>
    have zero : j = 0 := Fin.ext (by simpa using hj)
    subst j
    simpa [packRows] using Segment.stop (M:=machine P N) (cfg N (.seek 0 op) L R L.length)
      (show (-1:ℤ)≤L.length ∧ (L.length:ℤ)≤cap by simp [packRows] at bound; omega)
  | cons w ws ih =>
    have pos : j.val ≠ 0 := by simp at hj; omega
    let preL := (w.map bit).reverse++L
    let j' : Fin (k+1) := ⟨j.val-1,by omega⟩
    have chunk : packRows (w::ws)=w.map bit++(.sep::packRows ws) := by simp [packRows,List.append_assoc]
    have size : (packRows (w::ws)).length=w.length+1+(packRows ws).length := by simp [chunk]; omega
    rw [size] at bound
    have sl : preL.length=w.length+L.length := by simp [preL]
    have bnd : (-1:ℤ)≤(L.length:ℤ)+w.length ∧ (L.length:ℤ)+w.length≤cap := by omega
    have part := skipBits P N j op w L (.sep::packRows ws++R) cap pos (by omega)
    have one := right P N (.seek j op) (.seek j' op) .sep preL (packRows ws++R) (L.length+w.length)
      (by simp [transition,pos,j'])
    have tail := ih j' (.sep::preL) (by simp [j',hj]) (by simp [sl]; omega)
    have e : (((.sep::preL).length:ℕ):ℤ)=(L.length:ℤ)+w.length+1 := by simp [sl]; omega
    rw [e] at tail
    have path := join part (Segment.cons bnd one tail)
    convert path using 1 <;> simp [chunk,preL,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,Int.add_comm,Int.add_left_comm,Int.add_assoc]

end Ssc.StackCode.Physical


